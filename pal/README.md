# Verifying mimalloc with PAL

PAL translates the annotated C into F*/Pulse, and Pulse checks memory safety
against the contracts. The goal is memory safety first and then functional
correctness. The Verus clone of mimalloc
(https://github.com/verus-lang/verified-memory-allocator) guides the
invariants.

## Running

```sh
source ../../toolchain/env.sh       # PAL_DIR, F* nightly, clang-20, z3
make -C pal -j64                    # translate, then verify every generated module
make -C pal translate               # translation only (log: pal/build/translate.log)
make -C pal -k verify JOBS=48       # verify, continuing past failures
```

The toolchain lives next to this repository: `../toolchain` (F* nightly and
`env.sh`) and `../pal` (the PAL checkout built with `cargo build --release`).

Only the bodies listed in `FUNCS` in the `Makefile` are translated and checked.
Every other function is an external declaration, and its contract is assumed:
either the annotated one or PAL's default ownership contract.

## Layout

- `pal-config.h`: the configuration that is verified, force-included. It is a
  release build with no secure mode, statistics, padding, guarded pages,
  sampling, tracking, free-list encoding, QSBR, MTE or PAC.
- `../include/mimalloc/pal.h`: the annotation macros. They are empty unless
  `C2PULSE` is defined, so normal builds are unaffected.
- `proofs/MiPal.fst`: the hand-written specification vocabulary and ghost
  lemmas.
  - `blocks q bsize hd l`: a NULL-terminated free list whose cells are
    `bsize`-sized blocks of the page allocation `q`.
  - `page_lists`: a page's `free` and `local_free` lists.
  - `free_block`, `block_tail`, `seg`: list segments.
  - `walk`: the partial traversal used by the collectors.
  - The ghost steps for extend, pop, push, the walks and appends.
- The annotations are in `src/alloc/{page.c,alloc.c,free.c,page.h}` and
  `include/mimalloc/{arch.h,atomic.h,alloc/page.h,util/options.h}`.

## What is verified

See `PROGRESS.md` for coverage per translation unit and every verified
contract; regenerate it with `python3 pal/progress.py` after a verification run.

Memory safety (no out-of-bounds or untyped access, and no leaked or duplicated
block ownership except where noted) of:

| Function | What it does |
|---|---|
| `mi_block_next`, `mi_block_set_next*`, `mi_block_encode/decode`, `mi_page_block_at`, ... | free-list link codec and block arithmetic |
| `mi_page_free_list_extend` | carves fresh blocks into the free list |
| `mi_page_malloc_zero` | allocation fast path (pop) |
| `mi_free_block_local` (with `mi_block_free_clear`, `mi_check_double_free`, ...) | local free (push onto `local_free`) |
| `mi_page_thread_collect_to_local` | moves a thread-free list onto `local_free` |
| `mi_page_local_free_to_free_now`, `_mi_page_free_collect` | moves or appends `local_free` onto `free` |

## Trusted base and assumptions

- **Toolchain:** PAL, F*/Pulse, Z3 and the Palow memory model (PNVI-ae-udi
  provenance).
- **Configuration:** `pal-config.h`. Other configurations are not covered.
- **Atomics shim** (`atomic.h`, `C2PULSE` only): atomic operations are plain
  accesses. This is sound only for state that the verified code owns
  exclusively. `xthread_free` is shared, so code touching it is trusted (next
  item).
- **Trusted contracts** (external or `_pal_admit` bodies):
  - `mi_ptr_unpack`: integer-to-pointer cast within an exposed allocation.
  - `mi_page_thread_free_collect`: the atomic swap of `xthread_free`. Its
    contract hands the caller ownership of the thread-freed blocks; a
    concurrency invariant must justify this (roadmap).
  - `_mi_page_retire`, `_mi_page_unfull`, `_mi_page_update_sample_countdown`:
    assumed to preserve the page's lists and geometry.
  - `_mi_malloc_generic`, `mi_malloc_generic_new`, `_mi_page_malloc_corrupted`,
    `mi_memzero_block`.
  - Every function not in `FUNCS` gets PAL's default contract (ownership in,
    ownership out).
- **Page assumptions:** callers supply the page's `page_lists` and
  geometry (`page_start`, `block_size`) and the `xused` arm. No verified code
  establishes this yet; `_mi_page_init` and `_mi_page_extend_free` will.
- **Deliberate weakenings:**
  - Pop returns ownership of `size` bytes, not the whole block.
  - On paths where corruption is detected (an invalid `next`), the unvisited
    list is leaked. This is safe, because a leak is not a safety violation.

## Roadmap

1. **Page invariant:** one predicate per page covering `free` and `local_free`,
   the used blocks, the raw tail beyond `capacity`, and the
   `capacity <= reserved` bounds. Then verify `_mi_page_extend_free`,
   `_mi_page_init` and `_mi_page_free_collect_partly`, and discharge the page
   assumptions above.
2. **Concurrency:** model `xthread_free` with a Pulse invariant that owns the
   thread-freed blocks, in the style of Verus's thread tokens. This replaces
   the atomics shim and the trusted `mi_page_thread_free_collect`, and covers
   `mi_free_block_mt`.
3. **Heaps, arenas, bitmaps and the page map**, with OS primitives (`mmap`,
   `madvise`) as trusted contracts.
4. **Functional correctness:**
   - Allocation returns a whole, distinct, `size`-usable block.
   - Free returns the block to its page.
   - List contents as multisets.
   - Used counts match.
   - Verus-style page and segment invariants.
