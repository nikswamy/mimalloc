#!/usr/bin/env python3
"""Regenerate PROGRESS.md: proof coverage per translation unit and per function.

    source ../../toolchain/env.sh && make -C pal verify && python3 pal/progress.py

Run from the repository root or from pal/. Bodies are counted with clang under
the verified configuration (pal-config.h). A function is `ok` when every PAL
module generated for its body (one per translation unit that includes it)
appears as verified in build/verify.log, and that log is newer than the
translation.
"""
import json, os, re, subprocess, sys, datetime

PAL = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(PAL)
os.chdir(ROOT)

mk = open("pal/Makefile").read()
SOURCES = re.search(r"^SOURCES\s*:=(.*)$", mk, re.M).group(1).replace("$(ROOT)/", "").split()
FUNCS = re.search(r"^FUNCS := (.*?)\nFUNCS \+=", mk, re.S | re.M).group(1).replace("\\", " ").split()
# The dashboard's translation units: each top-level .c under these
# directories, together with the .c files it #includes (free.c is part of
# alloc.c; prim.c pulls in the Linux unix/prim.c).
DIRS = ["alloc", "arena", "heap", "prim", "profile", "util"]
SKIP = {"src/alloc/alloc-override.c"}  # #included by static.c only


def included_c(path):
    res = []
    for m in re.finditer(r'^\s*#\s*include\s+"([^"]+\.c)"', open(path).read(), re.M):
        inc = os.path.normpath(os.path.join(os.path.dirname(path), m.group(1)))
        if inc not in res and (not inc.startswith("src/prim/") or "unix" in inc or inc.count("/") == 2):
            res.append(inc)
    return res


ALL_TUS = sorted(f"src/{d}/{f}" for d in DIRS for f in os.listdir(f"src/{d}")
                 if f.endswith(".c") and f"src/{d}/{f}" not in SKIP)
nested = {i for t in ALL_TUS for i in included_c(t)}
ALL_TUS = [t for t in ALL_TUS if t not in nested]
TU_FILES = {}
for t in ALL_TUS:
    files, todo = [], [t]
    while todo:
        f = todo.pop()
        if f not in files and os.path.exists(f):
            files.append(f)
            todo += included_c(f)
    TU_FILES[t] = files

def tu_name(path):  # src/alloc/page.c -> alloc__page
    d, f = path.split("/")[-2:]
    return f"{d}__{f[:-2]}"


SPEC = re.compile(r"\b_(requires|ensures|preserves|pal_admit)\b")


def ast(tu):
    out = subprocess.run(
        ["clang", "-fsyntax-only", "-DC2PULSE", "-Iinclude", "-include", "pal/pal-config.h",
         "-Xclang", "-ast-dump=json", tu],
        capture_output=True, text=True, check=True).stdout
    # Clang omits a location's file when it repeats, so track it in print order.
    st = {"file": None}
    defs, decls = {}, {}

    def track(l):
        """Update the current file from location `l`; return (file, offset) of its expansion."""
        if not isinstance(l, dict):
            return None
        res = None
        for sub in ("spellingLoc", "expansionLoc"):
            if sub in l:
                res = track(l[sub])
        if "offset" in l:
            if l.get("file"):
                st["file"] = l["file"]
            res = (st["file"], l["offset"])
        return res

    def walk(n, top):
        site = track(n.get("loc"))
        r = n.get("range", {})
        track(r.get("begin")); track(r.get("end"))
        if top and n.get("kind") == "FunctionDecl" and site and site[0] and not site[0].startswith("<"):
            f = os.path.normpath(site[0])
            line = open(f, "rb").read()[:site[1]].count(b"\n") + 1
            if any(c.get("kind") == "CompoundStmt" for c in n.get("inner", [])):
                defs[n["name"]] = (f, line)
            else:
                decls.setdefault(n["name"], []).append((f, line))
        for c in n.get("inner", []):
            walk(c, False)

    for n in json.loads(out).get("inner", []):
        walk(n, True)
    return defs, decls


def signature(site):
    """The declaration starting at `site`, up to its body or `;`."""
    f, line = site
    lines = open(f).read().split("\n")
    i = line - 1
    while i > 0 and lines[i - 1].strip().startswith(("_pal_admit", "static", "mi_decl", "__attribute")):
        i -= 1
    out = []
    for l in lines[i:i + 40]:
        out.append(l)
        s = l.split("//")[0].rstrip()
        if s.endswith("{") or s.endswith(";") or s.strip() == "{":
            break
    return "\n".join(out).rstrip().rstrip("{").rstrip()


defs, decls, tus_of, tu_bodies = {}, {}, {}, {}
for tu in ALL_TUS:
    d, ds = ast(tu)
    tu_bodies[tu] = [n for n, s in d.items() if s[0] in TU_FILES[tu]]
    for n, s in d.items():
        defs.setdefault(n, s)
        tus_of.setdefault(n, []).append(tu)
    for n, s in ds.items():
        decls.setdefault(n, set()).update(s)

out_dir, log = "pal/build/out", "pal/build/verify.log"
verified = set(re.findall(r"Verified module: (\S+)", open(log).read())) if os.path.exists(log) else set()
fresh = os.path.exists(log) and os.path.exists(f"{out_dir}/.stamp") and \
    os.path.getmtime(log) >= os.path.getmtime(f"{out_dir}/.stamp")
generated = {f[:-4] for f in os.listdir(out_dir) if f.endswith(".fst")} if os.path.isdir(out_dir) else set()


def modules(fn):
    pat = re.compile(rf"^FuncImpl_(__pal_tu_[0-9a-f]+_)?{re.escape(fn)}$")
    impl = [m for m in generated if pat.match(m)]
    return impl or [m for m in generated if re.match(rf"^Func_(__pal_tu_[0-9a-f]+_)?{re.escape(fn)}$", m)]


def status(fn):
    ms = modules(fn)
    if not ms:
        return "unchecked"
    if not all(m in verified for m in ms):
        return "failed"
    return "ok" if fresh else "stale"


def owner(path):
    for tu, files in TU_FILES.items():
        if path in files:
            return tu_name(tu)
    return path  # a header


def spec_of(fn):
    sites = sorted(decls.get(fn, ())) + [defs[fn]]
    return "\n".join(signature(s) for s in sites if SPEC.search(signature(s))) or signature(defs[fn])


rows = []
for fn in FUNCS:
    f, line = defs[fn]
    rows.append(dict(fn=fn, tu=owner(f), site=f"{f}:{line}", check=status(fn), spec=spec_of(fn)))

# Annotated functions whose bodies are not verified: their contracts are trusted.
trusted = []
for fn in sorted(set(decls) | set(defs)):
    if fn in FUNCS:
        continue
    sites = sorted(decls.get(fn, ())) + ([defs[fn]] if fn in defs else [])
    sigs = [(s, signature(s)) for s in sites]
    sigs = [(s, t) for s, t in sigs if SPEC.search(t)]
    if sigs:
        s, t = sigs[0]
        trusted.append(dict(fn=fn, site=f"{s[0]}:{s[1]}", why="`_pal_admit` body" if "_pal_admit" in t else "external contract", spec="\n".join(t for _, t in sigs)))

# Coverage per translation unit, then per header (static inline bodies).
cov = []
for tu, files in TU_FILES.items():
    bodies = tu_bodies[tu]
    ours = [r for r in rows if r["tu"] == tu_name(tu)]
    cov.append((tu_name(tu), len(bodies), len(ours), sum(r["check"] == "ok" for r in ours)))
hdr = {}
for n, (f, _) in defs.items():
    if f.startswith("include/") or f.endswith(".h"):
        hdr.setdefault(f, set()).add(n)
hcov = []
for f in sorted(hdr):
    ours = [r for r in rows if r["tu"] == f]
    if ours:
        hcov.append((f, len(hdr[f]), len(ours), sum(r["check"] == "ok" for r in ours)))

cfg = [l.split()[1:3] for l in open("pal/pal-config.h") if l.startswith("#define")]
when = datetime.datetime.fromtimestamp(os.path.getmtime(log), datetime.timezone.utc).strftime("%Y-%m-%dT%H:%MZ") if os.path.exists(log) else "never"



L = []
L.append("# PAL proof progress\n")
L.append("Generated by `pal/progress.py` from `pal/Makefile`, clang's AST and `pal/build/verify.log` "
         f"(last verification run: {when}). Do not edit by hand.\n")
L.append("Property: memory safety (no out-of-bounds, null, use-after-free or uninitialised access; "
         "block ownership tracked through the free lists), for single-threaded use of a page. "
         "See `pal/README.md` for the trusted base.\n")
L.append("Configuration (`pal/pal-config.h`): " + ", ".join(f"`{a}={b}`" for a, b in cfg) +
         ". Body counts below are for this configuration. A configuration with statistics, debug "
         "checks or profiling enabled has more bodies in the TUs that use them "
         "(`alloc__alloc`, `alloc__page`, `util__stats`, `profile__*`).\n")
L.append("## Coverage per translation unit\n")
L.append("total = function bodies defined in the .c (and the .c files it #includes); "
         "manifest = bodies listed in `FUNCS`; checked = F\\* module verified and up to date.\n")
L.append("| tu | total | manifest | checked |\n|---|--:|--:|--:|")
for t, n, m, c in sorted(cov):
    L.append(f"| {t} | {n} | {m} | {c} |")
L.append("\n### Header static inline bodies\n")
L.append("Headers with at least one verified body; total = bodies the header defines that the TUs above include.\n")
L.append("| header | total | manifest | checked |\n|---|--:|--:|--:|")
for f, n, m, c in hcov:
    L.append(f"| {f} | {n} | {m} | {c} |")
L.append(f"\nAll: {len(rows)} bodies in the manifest, {sum(r['check'] == 'ok' for r in rows)} checked.\n")
L.append("## Proven specs\n")
L.append("Each body also carries the implicit memory-safety spec.\n")
order = sorted(rows, key=lambda r: (r["tu"].endswith(".h"), r["tu"], r["fn"]))
L.append("| tu | fn | check | defined at |\n|---|---|---|---|")
for r in order:
    L.append(f"| {r['tu']} | `{r['fn']}` | {r['check']} | {r['site']} |")
L.append("\n### Contracts\n")
for r in order:
    L.append(f"#### `{r['fn']}` ({r['tu']}, {r['check']})\n\n```c\n{r['spec']}\n```\n")
L.append("## Trusted contracts\n")
L.append("Annotated functions whose bodies are not verified. Callers rely on these contracts.\n")
L.append("| fn | declared at | kind |\n|---|---|---|")
for t in trusted:
    L.append(f"| `{t['fn']}` | {t['site']} | {t['why']} |")
open("pal/PROGRESS.md", "w").write("\n".join(L) + "\n")
print(f"pal/PROGRESS.md: {len(rows)} bodies, {sum(r['check'] == 'ok' for r in rows)} ok, {len(trusted)} trusted")
