#!/usr/bin/env python3
"""Anti-slop gate for TRACE promise theorems (owner's rules, 2026-12-18).

Every premise of a TRACE theorem must be one of:
  (a) a pre-state fact a user or client can check   -> none of the TRACE theorems needs one yet
  (b) the global invariant at the genesis state      -> ALLOWED_INV
  (c) a trace (reachability) premise                 -> ALLOWED_TRACE
Named trust assumptions (oracle = Pyth, keeper/user liveness, runtime = svm-antt) live IN THE MODEL
(svm-antt Trace: ForeignOk / SplSpec / signersOk / Frame), never as theorem premises.
Universally quantified data binders (ids, NAV environment, PDA classification, read-only require
lists) are parameters, not assumptions: the theorem holds for every value. Any other premise (a
mid-run or post state, "the callee succeeds", a restated conclusion, an arbitrary record of facts)
fails the check. Exit status 1 on any violation.
"""
import re, sys, pathlib

ROOT = pathlib.Path(__file__).resolve().parent.parent
SVM = ROOT.parent / "svm-antt"
ALLOWED_DATA = [r"ℕ", r"Bool", r"Ix", r"Db", r"(svm\.Trace\.)?St", r"(perc\.Global\.)?Ids",
                r"(perc\.Vault\.Module\.)?VaultEnv", r"Ix → Db → List \(Bool × ℕ\)", r"ℕ → Bool", r"ℕ → ℕ"]
ALLOWED_INV = [r"AllP \(DexCons I\.core\) g\.db", r"Inv2 I\.core \((perc\.Global\.)?world I fresh env isPda pdaOf\) g\.db"]
ALLOWED_TRACE = [r"(svm\.Trace\.)?Reach \((perc\.Global\.)?world I fresh env isPda pdaOf\) g d"]

def source(mod):
    parts = mod.split(".")
    base = SVM if parts[0] == "svm" else ROOT
    return (base / "src" / ("/".join(parts[1:]) + ".antt")).read_text()

def signature(text, name):
    m = re.search(r"^pub " + re.escape(name) + r" :(.*?)\n(?=\S)", text, re.S | re.M)
    if not m:
        raise SystemExit(f"slop_check: {name} not found")
    return " ".join(m.group(1).split())

def split_arrows(sig):
    out, depth, cur, i = [], 0, "", 0
    while i < len(sig):
        c = sig[i]
        if c in "({[": depth += 1
        if c in ")}]": depth -= 1
        if depth == 0 and sig.startswith(" → ", i):
            out.append(cur.strip()); cur = ""; i += 3; continue
        cur += c; i += 1
    out.append(cur.strip())
    return out[:-1], out[-1]

def binders(part):
    bs = re.findall(r"\(([^():]+?) : ((?:[^()]|\([^()]*\))+)\)", part)
    rest = re.sub(r"\(([^():]+?) : ((?:[^()]|\([^()]*\))+)\)", "", part).strip()
    return bs, rest

def full(rx, s): return any(re.fullmatch(r, s) for r in rx)

bad, rows = 0, []
for line in (ROOT / "tools" / "promises.txt").read_text().splitlines():
    if not line.strip() or line.startswith("#"): continue
    scope, qual = line.split()
    mod, name = qual.rsplit(".", 1)
    prems, concl = split_arrows(signature(source(mod), name))
    for p in prems:
        bs, rest = binders(p)
        for names, ty in bs:
            ok = full(ALLOWED_DATA, ty.strip())
            rows.append((qual, f"∀ {names.strip()} : {ty.strip()}", "parameter" if ok else "NOT ALLOWED"))
            bad += not ok
        if rest:
            kind = "Inv at genesis" if full(ALLOWED_INV, rest) else "trace" if full(ALLOWED_TRACE, rest) else None
            rows.append((qual, rest, kind or "NOT ALLOWED"))
            bad += kind is None
for q, p, k in rows:
    print(f"{k:16} {q}: {p}")
print(f"slop_check: {bad} premise(s) outside the allow-list")
sys.exit(1 if bad else 0)
