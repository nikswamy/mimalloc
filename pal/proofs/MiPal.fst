module MiPal
(* Specification vocabulary for the PAL proof of mimalloc's page free lists.

   A free list is a NULL-terminated singly linked list of blocks inside a page's
   block area. A link is stored as the address of the next block (`mi_ptr_pack`),
   and decoded with the page start's provenance (`mi_ptr_unpack`), which is how
   the CHERI build of mimalloc works and what PNVI-ae-udi gives a plain build once
   the page area has been exposed. *)
#lang-pulse
open Pulse
open Pulse.Lib.C.Palow
open Pulse.Lib.C.Palow.Ptr
open Pulse.Lib.C.Palow.Bytes
open Pulse.Lib.C.Palow.Expose
module SZ = FStar.SizeT

(* `w` is the stored link of a pointer `n` *)
let encodes (w: UInt64.t) (n: ptr) : prop = UInt64.v w == addr_of n

(* The address computations of `mi_page_block_at` and `mi_block_after` *)
let block_at (ps: ptr) (bsize i: SZ.t) : ptr = ps +! Pulse.Lib.C.SizeT.mul_wrap i bsize

(* The result of decoding link `x` with authority `auth` *)
let decoded (auth: ptr) (x: UInt64.t) (r: ptr) : prop =
  (UInt64.v x == 0 ==> r == null) /\
  (UInt64.v x <> 0 ==> addr_of r == UInt64.v x /\ prov_of r == prov_of auth)

(* A non-null link can be decoded with authority `auth` *)
let link_ok (auth: ptr) (x: UInt64.t) : prop =
  UInt64.v x == 0 \/ in_footprint (prov_of auth) (UInt64.v x)

let logand_ones (x: UInt64.t)
  : Lemma (UInt64.logand x 18446744073709551615UL == x)
          [SMTPat (UInt64.logand x 18446744073709551615UL)]
  = assert_norm (UInt64.v 18446744073709551615UL == pow2 64 - 1);
    FStar.UInt.logand_lemma_2 #64 (UInt64.v x)

let addr_logand_ones () : Lemma (forall (x: UInt64.t). UInt64.logand x 18446744073709551615UL == x) = ()

(* ---------------------------------------------------------------------------
   Free blocks and free lists
   --------------------------------------------------------------------------- *)

module T = Pulse.Lib.C.Palow.Target
module L = FStar.List.Tot
open Struct_mi_block_s

(* The bytes of a block after its link cell *)
let block_tail (b: ptr) (bsize: SZ.t) : slprop =
  exists* (rest: bytes). mem_pts_to (b +! 8sz) 1.0R rest ** pure (len rest + 8 == SZ.v bsize)

(* A free block at `b` of `bsize` bytes whose link encodes `n` *)
let free_block (b: ptr) (bsize: SZ.t) (n: ptr) : slprop =
  exists* (v: struct_mi_block_s).
    struct_mi_block_s_pts_to b 1.0R v ** block_tail b bsize ** pure (encodes v.fld_next n)

(* What a list cell knows about its block's address: it is in the page's
   allocation `q`, so its link can be decoded with the page start's provenance *)
let cell_ok (q: prov) (b: ptr) : prop =
  prov_of b == q /\ addr_of b > 0 /\ in_footprint q (addr_of b)

(* A list segment from `hd` to `stop` through the blocks `l` *)
let rec seg (q: prov) (bsize: SZ.t) (hd: ptr) (l: list ptr) (stop: ptr)
  : Tot slprop (decreases l)
  = match l with
    | [] -> pure (hd == stop)
    | b :: tl -> exists* (n: ptr). pure (hd == b /\ cell_ok q b) ** free_block b bsize n ** seg q bsize n tl stop

(* A NULL-terminated free list *)
let blocks (q: prov) (bsize: SZ.t) (hd: ptr) (l: list ptr) : slprop = seg q bsize hd l null

(* `k` uninitialised bytes at `b` *)
let region (b: ptr) (k: int) : slprop =
  exists* (raw: bytes). mem_pts_to b 1.0R raw ** pure (len raw == k)

(* The blocks `b, b + bsize, ...` (`k` of them), as `mi_block_after` steps them *)
let rec run (b: ptr) (bsize: SZ.t) (k: nat) : Tot (list ptr) (decreases k) =
  if k = 0 then [] else b :: run (b +! bsize) bsize (k - 1)

ghost fn free_block_intro (b: ptr) (bsize: SZ.t) (n: ptr) (#v: struct_mi_block_s)
  requires struct_mi_block_s_pts_to b 1.0R v ** block_tail b bsize ** pure (encodes v.fld_next n)
  ensures  free_block b bsize n
{ fold (free_block b bsize n) }

ghost fn free_block_elim (b: ptr) (bsize: SZ.t) (n: ptr)
  requires free_block b bsize n
  ensures  exists* (v: struct_mi_block_s).
             struct_mi_block_s_pts_to b 1.0R v ** block_tail b bsize ** pure (encodes v.fld_next n)
{ unfold (free_block b bsize n) }

ghost fn seg_nil_intro (q: prov) (bsize: SZ.t) (hd: ptr)
  requires emp
  ensures  seg q bsize hd [] hd
{ fold (seg q bsize hd [] hd) }

ghost fn seg_nil_elim (q: prov) (bsize: SZ.t) (hd stop: ptr)
  requires seg q bsize hd [] stop
  ensures  pure (hd == stop)
{ unfold (seg q bsize hd [] stop) }

ghost fn seg_cons_intro (q: prov) (bsize: SZ.t) (b n: ptr) (tl: list ptr) (stop: ptr)
  requires free_block b bsize n ** seg q bsize n tl stop ** pure (cell_ok q b)
  ensures  seg q bsize b (b :: tl) stop
{ fold (seg q bsize b (b :: tl) stop) }

ghost fn seg_cons_elim (q: prov) (bsize: SZ.t) (hd b: ptr) (tl: list ptr) (stop: ptr)
  requires seg q bsize hd (b :: tl) stop
  ensures  exists* (n: ptr). pure (hd == b /\ cell_ok q b) ** free_block b bsize n ** seg q bsize n tl stop
{ unfold (seg q bsize hd (b :: tl) stop) }

ghost fn rec seg_snoc (q: prov) (bsize: SZ.t) (hd: ptr) (l: list ptr) (b n: ptr)
  requires seg q bsize hd l b ** free_block b bsize n ** pure (cell_ok q b)
  ensures  seg q bsize hd (L.append l [b]) n
  decreases l
{
  match l {
    [] -> {
      seg_nil_elim q bsize hd b;
      seg_nil_intro q bsize n;
      seg_cons_intro q bsize b n [] n;
      rewrite (seg q bsize b [b] n) as (seg q bsize hd (L.append l [b]) n);
    }
    x :: tl -> {
      seg_cons_elim q bsize hd x tl b;
      with m. assert (free_block x bsize m);
      seg_snoc q bsize m tl b n;
      seg_cons_intro q bsize x m (L.append tl [b]) n;
      rewrite (seg q bsize x (x :: L.append tl [b]) n) as (seg q bsize hd (L.append l [b]) n);
    }
  }
}

ghost fn rec seg_append (q: prov) (bsize: SZ.t) (hd: ptr) (l1: list ptr) (mid: ptr) (l2: list ptr) (stop: ptr)
  requires seg q bsize hd l1 mid ** seg q bsize mid l2 stop
  ensures  seg q bsize hd (L.append l1 l2) stop
  decreases l1
{
  match l1 {
    [] -> {
      seg_nil_elim q bsize hd mid;
      rewrite (seg q bsize mid l2 stop) as (seg q bsize hd (L.append l1 l2) stop);
    }
    x :: tl -> {
      seg_cons_elim q bsize hd x tl mid;
      with m. assert (free_block x bsize m);
      seg_append q bsize m tl mid l2 stop;
      seg_cons_intro q bsize x m (L.append tl l2) stop;
      rewrite (seg q bsize x (x :: L.append tl l2) stop) as (seg q bsize hd (L.append l1 l2) stop);
    }
  }
}

(* What the head of a free list tells a reader of a link to it *)
ghost fn blocks_head (q: prov) (bsize: SZ.t) (hd: ptr) (l: list ptr)
  preserves blocks q bsize hd l
  ensures   pure ((Nil? l ==> hd == null) /\ (Cons? l ==> hd == L.hd l /\ cell_ok q hd))
{
  match l {
    [] -> {
      unfold (blocks q bsize hd l);
      seg_nil_elim q bsize hd null;
      seg_nil_intro q bsize null;
      rewrite (seg q bsize null [] null) as (blocks q bsize hd l);
    }
    x :: tl -> {
      unfold (blocks q bsize hd l);
      seg_cons_elim q bsize hd x tl null;
      with m. assert (free_block x bsize m);
      seg_cons_intro q bsize x m tl null;
      rewrite (seg q bsize x (x :: tl) null) as (blocks q bsize hd l);
    }
  }
}

(* A link to the head of a free list in page allocation `q` can be decoded *)
let link_to_blocks (auth: ptr) (w: UInt64.t) (hd: ptr) (l: list ptr)
  : Lemma (requires encodes w hd /\
                    (Nil? l ==> hd == null) /\ (Cons? l ==> cell_ok (prov_of auth) hd))
          (ensures  link_ok auth w)
  = null_addr

(* Decoding such a link gives back the head itself *)
let decoded_head (auth: ptr) (w: UInt64.t) (hd r: ptr) (l: list ptr)
  : Lemma (requires encodes w hd /\ decoded auth w r /\
                    (Nil? l ==> hd == null) /\ (Cons? l ==> cell_ok (prov_of auth) hd))
          (ensures  r == hd)
  = null_addr;
    if UInt64.v w = 0 then (if Cons? l then () else ())
    else ptr_ext r hd

(* ---------------------------------------------------------------------------
   Building a fresh free list (`mi_page_free_list_extend`)
   --------------------------------------------------------------------------- *)

(* What extending a page's free list by `extend` blocks needs of the page: the
   blocks are 8-aligned and at least a link cell wide, and the whole block area
   up to the new capacity lies below the end of the address space *)
let ext_ok (ps: ptr) (bsize: SZ.t) (cap: nat) (extend: SZ.t) : prop =
  SZ.v bsize >= 8 /\ SZ.v bsize % 8 == 0 /\ SZ.v extend >= 1 /\
  addr_of ps > 0 /\ addr_of ps + (cap + SZ.v extend) * SZ.v bsize < T.addr_limit /\
  aligned ps 8sz

let block_at_addr (ps: ptr) (bsize i: SZ.t)
  : Lemma (requires addr_of ps + SZ.v i * SZ.v bsize < T.addr_limit)
          (ensures  addr_of (block_at ps bsize i) == addr_of ps + SZ.v i * SZ.v bsize /\
                    prov_of (block_at ps bsize i) == prov_of ps)
          [SMTPat (block_at ps bsize i)]
  = addr_of_add_nowrap ps (Pulse.Lib.C.SizeT.mul_wrap i bsize)

let aligned_mul8 (a: ptr) (i bsize: nat)
  : Lemma (requires aligned a 8sz /\ bsize % 8 == 0 /\ i * bsize < T.addr_limit)
          (ensures  aligned (a +! SZ.uint_to_t (i * bsize)) 8sz)
  = Pulse.Lib.C.Palow.CTypes.size_t_fits (i * bsize);
    FStar.Math.Lemmas.lemma_mod_mul_distr_r i bsize 8;
    aligned_add a 8sz (SZ.uint_to_t (i * bsize))

(* The first new block, and the last one, as the C computes them *)
let ext_bounds (ps: ptr) (bsize: SZ.t) (cap: nat) (extend: SZ.t) (i j: SZ.t)
  : Lemma (requires ext_ok ps bsize cap extend /\ SZ.v i == cap /\ SZ.v j == cap + SZ.v extend - 1)
          (ensures  addr_of (block_at ps bsize i) == addr_of ps + cap * SZ.v bsize /\
                    addr_of (block_at ps bsize j) == addr_of (block_at ps bsize i) + (SZ.v extend - 1) * SZ.v bsize /\
                    prov_of (block_at ps bsize i) == prov_of ps /\
                    prov_of (block_at ps bsize j) == prov_of ps /\
                    aligned (block_at ps bsize i) 8sz /\
                    addr_of (block_at ps bsize i) + SZ.v extend * SZ.v bsize < T.addr_limit)
  = FStar.Math.Lemmas.distributivity_add_left cap (SZ.v extend) (SZ.v bsize);
    FStar.Math.Lemmas.distributivity_sub_left (cap + SZ.v extend) 1 (SZ.v bsize);
    FStar.Math.Lemmas.distributivity_sub_left (SZ.v extend) 1 (SZ.v bsize);
    block_at_addr ps bsize i;
    block_at_addr ps bsize j;
    Pulse.Lib.C.Palow.CTypes.size_t_fits (SZ.v i * SZ.v bsize);
    assert (Pulse.Lib.C.SizeT.mul_wrap i bsize == SZ.uint_to_t (cap * SZ.v bsize));
    aligned_mul8 ps cap (SZ.v bsize)

(* The loop invariant: the blocks before `blk` are a list segment, and the
   rest of the new area is still raw *)
let ext_inv (q: prov) (bsize: SZ.t) (start blk: ptr) (extend: nat) : slprop =
  exists* (l: list ptr).
    seg q bsize start l blk ** region blk ((extend - L.length l) * SZ.v bsize) **
    pure (L.length l < extend /\ addr_of blk == addr_of start + L.length l * SZ.v bsize /\
          prov_of blk == q /\ aligned blk 8sz /\ SZ.v bsize >= 8 /\ SZ.v bsize % 8 == 0 /\
          addr_of start > 0)

(* The loop body, between taking the next block off the raw area and linking it *)
let ext_mid (q: prov) (bsize: SZ.t) (start blk: ptr) (extend: nat) (l: list ptr) : slprop =
  seg q bsize start l blk ** block_tail blk bsize **
  region (blk +! bsize) ((extend - L.length l - 1) * SZ.v bsize) **
  pure (L.length l < extend /\ addr_of blk == addr_of start + L.length l * SZ.v bsize /\
        cell_ok q blk /\ aligned blk 8sz /\ SZ.v bsize >= 8 /\ SZ.v bsize % 8 == 0 /\
        addr_of blk + (extend - L.length l) * SZ.v bsize < T.addr_limit /\ addr_of start > 0)

ghost fn ext_init (q: prov) (bsize: SZ.t) (start: ptr) (extend: SZ.t)
  requires region start (SZ.v extend * SZ.v bsize)
  requires pure (prov_of start == q /\ aligned start 8sz /\ SZ.v extend >= 1 /\ addr_of start > 0 /\
                 SZ.v bsize >= 8 /\ SZ.v bsize % 8 == 0)
  ensures  ext_inv q bsize start start (SZ.v extend)
{
  seg_nil_intro q bsize start;
  rewrite (region start (SZ.v extend * SZ.v bsize))
       as (region start ((SZ.v extend - L.length #ptr []) * SZ.v bsize));
  fold (ext_inv q bsize start start (SZ.v extend))
}

(* Take one block of `bsize` bytes off the front of a raw area *)
ghost fn carve (b: ptr) (bsize: SZ.t) (k: int)
  requires region b k
  requires pure (SZ.v bsize >= 8 /\ k >= SZ.v bsize /\ aligned b 8sz)
  ensures  struct_mi_block_s_pts_to_uninit b ** block_tail b bsize ** region (b +! bsize) (k - SZ.v bsize)
  ensures  pure (in_footprint (prov_of b) (addr_of b) /\ addr_of b + k < T.addr_limit)
{
  unfold (region b k);
  with raw. assert (mem_pts_to b 1.0R raw);
  mem_pts_to_footprint b;
  mem_pts_to_fits b;
  mem_split b bsize;
  mem_split b 8sz;
  struct_mi_block_s_claim_uninit b;
  fold (block_tail b bsize);
  fold (region (b +! bsize) (k - SZ.v bsize))
}

let mul_lt_cancel (a c: nat) (b: pos)
  : Lemma (requires a * b < c * b) (ensures a < c)
  = if a >= c then FStar.Math.Lemmas.lemma_mult_le_right b c a

ghost fn ext_open (q: prov) (bsize: SZ.t) (start blk: ptr) (extend: nat)
  requires ext_inv q bsize start blk extend
  ensures  exists* (l: list ptr). ext_mid q bsize start blk extend l
  ensures  struct_mi_block_s_pts_to_uninit blk
{
  unfold (ext_inv q bsize start blk extend);
  with l. assert (seg q bsize start l blk);
  FStar.Math.Lemmas.distributivity_sub_left (extend - L.length l) 1 (SZ.v bsize);
  FStar.Math.Lemmas.lemma_mult_le_right (SZ.v bsize) 1 (extend - L.length l);
  carve blk bsize ((extend - L.length l) * SZ.v bsize);
  null_addr;
  rewrite (region (blk +! bsize) ((extend - L.length l) * SZ.v bsize - SZ.v bsize))
       as (region (blk +! bsize) ((extend - L.length l - 1) * SZ.v bsize));
  fold (ext_mid q bsize start blk extend l)
}

ghost fn ext_close (q: prov) (bsize: SZ.t) (start blk next: ptr) (extend: nat) (#l: list ptr)
  requires ext_mid q bsize start blk extend l
  requires exists* (v: struct_mi_block_s). struct_mi_block_s_pts_to blk 1.0R v ** pure (encodes v.fld_next next)
  requires pure (next == blk +! bsize /\ addr_of blk < addr_of start + (extend - 1) * SZ.v bsize)
  ensures  ext_inv q bsize start next extend
{
  unfold (ext_mid q bsize start blk extend l);
  free_block_intro blk bsize next;
  seg_snoc q bsize start l blk next;
  L.append_length l [blk];
  mul_lt_cancel (L.length l) (extend - 1) (SZ.v bsize);
  FStar.Math.Lemmas.lemma_mult_le_right (SZ.v bsize) 1 (extend - L.length l);
  addr_of_add_nowrap blk bsize;
  FStar.Math.Lemmas.distributivity_add_left (L.length l) 1 (SZ.v bsize);
  aligned_add blk 8sz bsize;
  rewrite (region (blk +! bsize) ((extend - L.length l - 1) * SZ.v bsize))
       as (region next ((extend - L.length (L.append l [blk])) * SZ.v bsize));
  fold (ext_inv q bsize start next extend)
}

let exit_len (a e: nat) (b: pos)
  : Lemma (requires a < e /\ ~(a * b < (e - 1) * b)) (ensures a == e - 1)
  = if a < e - 1 then FStar.Math.Lemmas.lemma_mult_lt_right b a (e - 1)

ghost fn ext_exit (q: prov) (bsize: SZ.t) (start blk last: ptr) (extend: nat)
  requires ext_inv q bsize start blk extend
  requires pure (~(addr_of blk < addr_of last) /\
                 addr_of last == addr_of start + (extend - 1) * SZ.v bsize /\ prov_of last == q)
  ensures  exists* (l: list ptr). seg q bsize start l last ** pure (L.length l + 1 == extend)
  ensures  struct_mi_block_s_pts_to_uninit last ** block_tail last bsize ** pure (cell_ok q last /\ blk == last)
{
  unfold (ext_inv q bsize start blk extend);
  with l. assert (seg q bsize start l blk);
  exit_len (L.length l) extend (SZ.v bsize);
  carve blk bsize ((extend - L.length l) * SZ.v bsize);
  null_addr;
  ptr_ext blk last;
  unfold (region (blk +! bsize) ((extend - L.length l) * SZ.v bsize - SZ.v bsize));
  with raw. assert (mem_pts_to (blk +! bsize) 1.0R raw);
  mem_pts_to_empty (blk +! bsize) 1.0R raw;
  rewrite (mem_pts_to (blk +! bsize) 1.0R raw) as emp;
  rewrite each blk as last;
}

ghost fn retarget_uninit (x y: ptr)
  requires struct_mi_block_s_pts_to_uninit x ** pure (x == y)
  ensures  struct_mi_block_s_pts_to_uninit y
{ rewrite (struct_mi_block_s_pts_to_uninit x) as (struct_mi_block_s_pts_to_uninit y) }

ghost fn retarget_block (x y: ptr) (#v: struct_mi_block_s)
  requires struct_mi_block_s_pts_to x 1.0R v ** pure (x == y)
  ensures  struct_mi_block_s_pts_to y 1.0R v
{ rewrite (struct_mi_block_s_pts_to x 1.0R v) as (struct_mi_block_s_pts_to y 1.0R v) }

(* Link the last new block to the old free list *)
ghost fn ext_finish (q q2: prov) (bsize: SZ.t) (start last f: ptr) (#l #l0: list ptr)
  requires seg q bsize start l last ** free_block last bsize f ** blocks q2 bsize f l0
  requires pure (cell_ok q last /\ q == q2)
  ensures  blocks q2 bsize start (L.append l (last :: l0))
{
  rewrite each q as q2;
  unfold (blocks q2 bsize f l0);
  seg_cons_intro q2 bsize last f l0 null;
  seg_append q2 bsize start l last (last :: l0) null;
  fold (blocks q2 bsize start (L.append l (last :: l0)))
}

(* ---------------------------------------------------------------------------
   Popping the head of a free list (`mi_page_malloc_zero`)
   --------------------------------------------------------------------------- *)

open Pulse.Lib.C.Palow.Nullable

(* At least `k` bytes the user may use *)
let ublk (r: ptr) (k: nat) : slprop =
  exists* (m: nat). region r m ** pure (m >= k)

(* What an allocation returns: a block of at least `k` bytes, or NULL *)
let ublock (r: ptr) (k: SZ.t) : slprop = unless_null r (ublk r (SZ.v k))

(* Take the head off a non-empty free list: the head's link cell and tail, and
   the rest of the list starting where its link points *)
ghost fn pop_open (auth: ptr) (bsize: SZ.t) (hd: ptr) (#l: list ptr)
  requires blocks (prov_of auth) bsize hd l ** pure (~(hd == null))
  ensures  exists* (v: struct_mi_block_s) (n: ptr) (tl: list ptr).
             struct_mi_block_s_pts_to hd 1.0R v ** block_tail hd bsize **
             blocks (prov_of auth) bsize n tl **
             pure (link_ok auth v.fld_next /\ encodes v.fld_next n /\
                   (Nil? tl ==> n == null) /\ (Cons? tl ==> cell_ok (prov_of auth) n) /\
                   cell_ok (prov_of auth) hd)
{
  blocks_head (prov_of auth) bsize hd l;
  match l {
    [] -> { unreachable () }
    x :: tl -> {
      unfold (blocks (prov_of auth) bsize hd l);
      rewrite (seg (prov_of auth) bsize hd l null) as (seg (prov_of auth) bsize hd (x :: tl) null);
      seg_cons_elim (prov_of auth) bsize hd x tl null;
      with n. assert (free_block x bsize n);
      free_block_elim x bsize n;
      rewrite each x as hd;
      fold (blocks (prov_of auth) bsize n tl);
      blocks_head (prov_of auth) bsize n tl;
      with v. assert (struct_mi_block_s_pts_to hd 1.0R v);
      link_to_blocks auth v.fld_next n tl;
    }
  }
}

(* The decoded link names the rest of the list *)
ghost fn pop_next (auth: ptr) (bsize: SZ.t) (x: UInt64.t) (r: ptr) (#n: ptr) (#tl: list ptr)
  requires blocks (prov_of auth) bsize n tl
  requires pure (encodes x n /\ decoded auth x r /\
                 (Nil? tl ==> n == null) /\ (Cons? tl ==> cell_ok (prov_of auth) n))
  ensures  blocks (prov_of auth) bsize r tl
{
  decoded_head auth x n r tl;
  rewrite each n as r
}

(* A popped block as `k <= bsize` bytes for the user *)
ghost fn block_to_user (b: ptr) (bsize k: SZ.t) (#v: struct_mi_block_s)
  requires struct_mi_block_s_pts_to b 1.0R v ** block_tail b bsize
  requires pure (SZ.v k <= SZ.v bsize)
  ensures  ublock b k
{
  struct_mi_block_s_reveal b;
  with r0. assert (mem_pts_to b 1.0R r0);
  struct_mi_block_s_repr_len v r0;
  unfold (block_tail b bsize);
  mem_join b #_ #r0 8sz;
  fold (region b (SZ.v bsize));
  fold (ublk b (SZ.v k));
  intro_unless_null b (ublk b (SZ.v k));
  fold (ublock b k)
}

(* The bytes of a popped block, to be zeroed *)
ghost fn block_to_region (b: ptr) (bsize: SZ.t) (#v: struct_mi_block_s)
  requires struct_mi_block_s_pts_to b 1.0R v ** block_tail b bsize
  ensures  region b (SZ.v bsize)
{
  struct_mi_block_s_reveal b;
  with r0. assert (mem_pts_to b 1.0R r0);
  struct_mi_block_s_repr_len v r0;
  unfold (block_tail b bsize);
  mem_join b #_ #r0 8sz;
  fold (region b (SZ.v bsize))
}

(* Zeroed bytes as `k <= bsize` bytes for the user *)
ghost fn region_to_user (b: ptr) (bsize k: SZ.t)
  requires region b (SZ.v bsize) ** pure (SZ.v k <= SZ.v bsize)
  ensures  ublock b k
{
  fold (ublk b (SZ.v k));
  intro_unless_null b (ublk b (SZ.v k));
  fold (ublock b k)
}

(* Put a popped head back (the list is left as it was) *)
ghost fn pop_undo (auth: ptr) (bsize: SZ.t) (hd: ptr) (#v: struct_mi_block_s) (#n: ptr) (#tl: list ptr)
  requires struct_mi_block_s_pts_to hd 1.0R v ** block_tail hd bsize ** blocks (prov_of auth) bsize n tl
  requires pure (encodes v.fld_next n /\ cell_ok (prov_of auth) hd)
  ensures  exists* (l: list ptr). blocks (prov_of auth) bsize hd l
{
  free_block_intro hd bsize n;
  unfold (blocks (prov_of auth) bsize n tl);
  seg_cons_intro (prov_of auth) bsize hd n tl null;
  fold (blocks (prov_of auth) bsize hd (hd :: tl))
}

(* ---------------------------------------------------------------------------
   Pushing a freed block (`mi_free_block_local`)
   --------------------------------------------------------------------------- *)

(* A page's two thread-local free lists, `free` and `local_free` *)
let page_lists (ps: ptr) (bsize: SZ.t) (free lfree: ptr) : slprop =
  exists* (l1 l2: list ptr). blocks (prov_of ps) bsize free l1 ** blocks (prov_of ps) bsize lfree l2

(* Turn a freed block back into a link cell and a tail *)
ghost fn push_open (ps: ptr) (bsize: SZ.t) (b free lfree: ptr)
  requires page_lists ps bsize free lfree ** region b (SZ.v bsize)
  requires pure (aligned b 8sz /\ SZ.v bsize >= 8)
  ensures  struct_mi_block_s_pts_to_uninit b ** block_tail b bsize
  ensures  exists* (l1 l2: list ptr). blocks (prov_of ps) bsize free l1 ** blocks (prov_of ps) bsize lfree l2
{
  unfold (page_lists ps bsize free lfree);
  carve b bsize (SZ.v bsize);
  unfold (region (b +! bsize) (SZ.v bsize - SZ.v bsize));
  with raw. assert (mem_pts_to (b +! bsize) 1.0R raw);
  mem_pts_to_empty (b +! bsize) 1.0R raw;
  rewrite (mem_pts_to (b +! bsize) 1.0R raw) as emp
}

(* The block, now linked to the old `local_free`, heads the new one *)
ghost fn push_close (ps: ptr) (bsize: SZ.t) (b free lfree: ptr) (#v: struct_mi_block_s) (#l1 #l2: list ptr)
  requires struct_mi_block_s_pts_to b 1.0R v ** block_tail b bsize
  requires blocks (prov_of ps) bsize free l1 ** blocks (prov_of ps) bsize lfree l2
  requires pure (encodes v.fld_next lfree /\ cell_ok (prov_of ps) b)
  ensures  page_lists ps bsize free b
{
  free_block_intro b bsize lfree;
  unfold (blocks (prov_of ps) bsize lfree l2);
  seg_cons_intro (prov_of ps) bsize b lfree l2 null;
  fold (blocks (prov_of ps) bsize b (b :: l2));
  fold (page_lists ps bsize free b)
}

(* Drop a region on a path that cannot be taken *)
ghost fn dead_region (b: ptr) (n: nat)
  requires region b n ** pure False
  ensures  emp
{ unreachable () }

(* ---------------------------------------------------------------------------
   Walking a free list to its last block (`mi_page_thread_collect_to_local`,
   the forced append in `_mi_page_free_collect`)
   --------------------------------------------------------------------------- *)

(* A walk from `hd` that has visited up to `last` (NULL before the first step)
   and is about to visit `next` *)
let walked (q: prov) (bsize: SZ.t) (hd last next: ptr) : slprop =
  if is_null last then emp
  else exists* (l: list ptr). seg q bsize hd l last ** free_block last bsize next ** pure (cell_ok q last)

let walk (q: prov) (bsize: SZ.t) (hd last next: ptr) : slprop =
  pure (is_null last ==> next == hd) ** walked q bsize hd last next

ghost fn walk_init (q: prov) (bsize: SZ.t) (hd: ptr)
  requires emp
  ensures  walk q bsize hd null hd
{
  rewrite emp as (walked q bsize hd null hd);
  fold (walk q bsize hd null hd)
}

(* Visit `next`: everything before it is a segment, and its cell is open *)
ghost fn walk_open (auth: ptr) (bsize: SZ.t) (hd last next: ptr) (#l: list ptr)
  requires walk (prov_of auth) bsize hd last next ** blocks (prov_of auth) bsize next l
  requires pure (~(next == null))
  ensures  exists* (pre: list ptr) (v: struct_mi_block_s) (n: ptr) (tl: list ptr).
             seg (prov_of auth) bsize hd pre next **
             struct_mi_block_s_pts_to next 1.0R v ** block_tail next bsize **
             blocks (prov_of auth) bsize n tl **
             pure (link_ok auth v.fld_next /\ encodes v.fld_next n /\
                   (Nil? tl ==> n == null) /\ (Cons? tl ==> cell_ok (prov_of auth) n) /\
                   cell_ok (prov_of auth) next)
{
  pop_open auth bsize next;
  unfold (walk (prov_of auth) bsize hd last next);
  if (is_null last) {
    rewrite (walked (prov_of auth) bsize hd last next) as emp;
    seg_nil_intro (prov_of auth) bsize next;
    rewrite (seg (prov_of auth) bsize next [] next) as (seg (prov_of auth) bsize hd [] next);
  } else {
    rewrite (walked (prov_of auth) bsize hd last next)
         as (exists* (l: list ptr). seg (prov_of auth) bsize hd l last ** free_block last bsize next ** pure (cell_ok (prov_of auth) last));
    with pl. assert (seg (prov_of auth) bsize hd pl last);
    seg_snoc (prov_of auth) bsize hd pl last next;
  }
}

(* The visited block, its link decoded to `r`, becomes the walk's last *)
ghost fn walk_close (auth: ptr) (bsize: SZ.t) (hd b: ptr) (x: UInt64.t) (r: ptr)
  (#pre: list ptr) (#v: struct_mi_block_s) (#n: ptr) (#tl: list ptr)
  requires seg (prov_of auth) bsize hd pre b **
           struct_mi_block_s_pts_to b 1.0R v ** block_tail b bsize **
           blocks (prov_of auth) bsize n tl
  requires pure (x == v.fld_next /\ encodes v.fld_next n /\ decoded auth x r /\
                 (Nil? tl ==> n == null) /\ (Cons? tl ==> cell_ok (prov_of auth) n) /\
                 cell_ok (prov_of auth) b)
  ensures  walk (prov_of auth) bsize hd b r ** blocks (prov_of auth) bsize r tl
{
  decoded_head auth x n r tl;
  rewrite each n as r;
  free_block_intro b bsize r;
  null_addr;
  assert pure (~(is_null b));
  rewrite (exists* (l: list ptr). seg (prov_of auth) bsize hd l b ** free_block b bsize r ** pure (cell_ok (prov_of auth) b))
       as (walked (prov_of auth) bsize hd b r);
  fold (walk (prov_of auth) bsize hd b r)
}

(* Give up on a walk (the blocks are leaked) *)
ghost fn walk_drop (q: prov) (bsize: SZ.t) (hd last next: ptr)
  requires walk q bsize hd last next ** (exists* (l: list ptr). blocks q bsize next l)
  ensures  emp
{
  drop_ (walk q bsize hd last next);
  drop_ (exists* (l: list ptr). blocks q bsize next l)
}

(* The walk reached the end: open the last cell for relinking, and the page's
   lists for appending *)
ghost fn walk_finish (ps: ptr) (bsize: SZ.t) (hd last next free lfree: ptr)
  requires walk (prov_of ps) bsize hd last next ** (exists* (l: list ptr). blocks (prov_of ps) bsize next l)
  requires page_lists ps bsize free lfree
  requires pure (next == null /\ ~(hd == null))
  ensures  exists* (pre: list ptr) (l1 l2: list ptr).
             seg (prov_of ps) bsize hd pre last ** struct_mi_block_s_pts_to_uninit last ** block_tail last bsize **
             blocks (prov_of ps) bsize free l1 ** blocks (prov_of ps) bsize lfree l2 **
             pure (cell_ok (prov_of ps) last)
{
  drop_ (exists* (l: list ptr). blocks (prov_of ps) bsize next l);
  unfold (page_lists ps bsize free lfree);
  unfold (walk (prov_of ps) bsize hd last next);
  if (is_null last) {
    rewrite (walked (prov_of ps) bsize hd last next) as emp;
    unreachable ()
  } else {
    rewrite (walked (prov_of ps) bsize hd last next)
         as (exists* (l: list ptr). seg (prov_of ps) bsize hd l last ** free_block last bsize next ** pure (cell_ok (prov_of ps) last));
    free_block_elim last bsize next;
    with v. assert (struct_mi_block_s_pts_to last 1.0R v);
    struct_mi_block_s_forget last;
  }
}

(* Relink the walked list's last block to `lfree`: the walked list heads the
   new `local_free` *)
ghost fn walk_link (ps: ptr) (bsize: SZ.t) (hd last free lfree: ptr)
  (#pre: list ptr) (#v: struct_mi_block_s) (#l1 #l2: list ptr)
  requires seg (prov_of ps) bsize hd pre last ** struct_mi_block_s_pts_to last 1.0R v ** block_tail last bsize **
           blocks (prov_of ps) bsize free l1 ** blocks (prov_of ps) bsize lfree l2
  requires pure (encodes v.fld_next lfree /\ cell_ok (prov_of ps) last)
  ensures  page_lists ps bsize free hd
{
  free_block_intro last bsize lfree;
  unfold (blocks (prov_of ps) bsize lfree l2);
  seg_cons_intro (prov_of ps) bsize last lfree l2 null;
  seg_append (prov_of ps) bsize hd pre last (last :: l2) null;
  fold (blocks (prov_of ps) bsize hd (L.append pre (last :: l2)));
  fold (page_lists ps bsize free hd)
}

(* ---------------------------------------------------------------------------
   Moving `local_free` to `free` (`_mi_page_free_collect`)
   --------------------------------------------------------------------------- *)

(* The free list, set aside while `local_free` is walked *)
let free_list (q: prov) (bsize: SZ.t) (hd: ptr) : slprop = exists* (l: list ptr). blocks q bsize hd l

ghost fn lists_open (ps: ptr) (bsize: SZ.t) (free lfree: ptr)
  requires page_lists ps bsize free lfree
  ensures  free_list (prov_of ps) bsize free ** (exists* (l2: list ptr). blocks (prov_of ps) bsize lfree l2)
{
  unfold (page_lists ps bsize free lfree);
  fold (free_list (prov_of ps) bsize free)
}

(* With `free` empty, `local_free` becomes `free` *)
ghost fn lists_take (ps: ptr) (bsize: SZ.t) (free lfree: ptr)
  requires page_lists ps bsize free lfree ** pure (free == null)
  ensures  page_lists ps bsize lfree null
{
  unfold (page_lists ps bsize free lfree);
  rewrite each free as null;
  fold (page_lists ps bsize lfree null)
}

(* The walk stopped after a block: open that block for relinking, dropping
   anything not visited *)
ghost fn walk_end (q: prov) (bsize: SZ.t) (hd last next: ptr)
  requires walk q bsize hd last next ** (exists* (l: list ptr). blocks q bsize next l)
  requires pure (~(is_null last))
  ensures  exists* (pre: list ptr).
             seg q bsize hd pre last ** struct_mi_block_s_pts_to_uninit last ** block_tail last bsize **
             pure (cell_ok q last)
{
  drop_ (exists* (l: list ptr). blocks q bsize next l);
  unfold (walk q bsize hd last next);
  rewrite (walked q bsize hd last next)
       as (exists* (l: list ptr). seg q bsize hd l last ** free_block last bsize next ** pure (cell_ok q last));
  free_block_elim last bsize next;
  with v. assert (struct_mi_block_s_pts_to last 1.0R v);
  struct_mi_block_s_forget last;
}

(* The visited part, relinked to `free`, is the new free list *)
ghost fn walk_append (q: prov) (bsize: SZ.t) (hd last free: ptr)
  (#pre: list ptr) (#v: struct_mi_block_s)
  requires seg q bsize hd pre last ** struct_mi_block_s_pts_to last 1.0R v ** block_tail last bsize **
           free_list q bsize free
  requires pure (encodes v.fld_next free /\ cell_ok q last)
  ensures  free_list q bsize hd
{
  unfold (free_list q bsize free);
  with l1. assert (blocks q bsize free l1);
  free_block_intro last bsize free;
  unfold (blocks q bsize free l1);
  seg_cons_intro q bsize last free l1 null;
  seg_append q bsize hd pre last (last :: l1) null;
  fold (blocks q bsize hd (L.append pre (last :: l1)));
  fold (free_list q bsize hd)
}

(* `local_free` was emptied *)
ghost fn lists_close (ps: ptr) (bsize: SZ.t) (free: ptr)
  requires free_list (prov_of ps) bsize free
  ensures  page_lists ps bsize free null
{
  unfold (free_list (prov_of ps) bsize free);
  seg_nil_intro (prov_of ps) bsize null;
  fold (blocks (prov_of ps) bsize null []);
  fold (page_lists ps bsize free null)
}
