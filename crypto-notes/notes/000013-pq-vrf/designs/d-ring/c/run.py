#!/usr/bin/env python3
"""Builds and runs the C prototype.     run.py time | test | taint | sanitize  [variant ...]
A variant is ascon-aes or ascon-shake, and optionally calc.py's budget for the seed tree in ms, as in ascon-aes-13."""
import json, math, os, statistics, subprocess, sys
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.dirname(HERE))
import calc
from crtmask import dot, gadget
BUILD, SEEDED = os.path.dirname(HERE)+"/build/c", "-D_SYS_RANDOM_H -Dgetrandom(p,n,f)=(fill(p,n),n) "      # the tests draw their coins from a fixed seed
VARIANTS = ["ascon-aes", "ascon-shake"]

def parameters(variant):
    _, _, *budget = variant.split("-"); return calc.table(10, preset=int(budget[0]) if budget else "small")
def header(p):
    q, sel = p["params"], calc.selector(1024, p["d"]); tau, b = q["tau"], q["depth"]
    G = gadget([b//tau+(i < b % tau) for i in range(tau)]); pull = lambda g: sum(dot(g, c) << r for r, c in enumerate(G["lift"]))
    K = lambda x: "{%#x, %#x}" % (x % 2**64, x >> 64 & 2**64-1)
    shape = dict(D=p["d"], TAU=tau, B=b, GRIND=q["grind"], TOPEN=q["t_open"], NSEL=len(sel), SELBITS=sum(sel)-len(sel), PLACES=math.prod(sel))
    small = {"int SEL[]": sel, "u32 MODULUS[]": G["mods"]}
    wide = dict(LIFT=G["lift"], FORM=[pull(g) for g in [1 << r for r in range(128)]+G["g"]], FMASK=G["f"], WTREE=G["Wt"], WPRODUCT=G["W"])
    return "".join([f"#define {k} {v}\n" for k, v in shape.items()] + [f"static const {k} = {{{', '.join(map(str, v))}}};\n" for k, v in small.items()] +
                   [f"static const K {k}[] = {{{', '.join(map(K, v))}}};\n" for k, v in wide.items()] + [f"static const K PRODUCT = {K(G['M'])};\n"])
def build(variant, target="ringvrf", source="main.c", flags=""):
    d = f"{BUILD}/{variant}/{target}.d"; os.makedirs(d, exist_ok=True); open(d+"/params.h", "w").write(header(parameters(variant)))
    subprocess.check_call([os.environ.get("CC", "clang"), *"-O3 -march=native -mprefer-vector-width=512 -fno-strict-aliasing -w".split(), *flags.split(),
                           f"-DHASHED={int('shake' in variant)}", "-I"+d, f"{HERE}/{source}", "-o", f"{d}/{target}"])
    return f"{d}/{target}"
def run(*cmd): return subprocess.run(cmd, stdout=subprocess.PIPE, text=True, check=True)
def taint(variant):      # MemorySanitizer on the AVX-512 build and Valgrind on one for AVX2, which must give the same proofs
    T = HERE+"/../../../code/taint"; check = lambda tool, flags, *controls: run("bash", T+"/c.sh", tool, build(variant, tool, flags=SEEDED+"-DTAINT "+flags)+" taint", *controls).stdout
    a = check("msan", "-g -fsanitize=memory -fno-sanitize-memory-param-retval", "output", "missed:selector")
    b = check("valgrind", f"-gdwarf-4 -DMEMCHECK -march=broadwell -maes -include {T}/avx512.h", "output", "selector")
    assert a.split("\n")[0].split()[-1] == b.split("\n")[0].split()[-1]; return "\n"+a+b

if __name__ == "__main__":
    mode, variants = sys.argv[1], sys.argv[2:] or VARIANTS
    if mode == "time":      # seven interleaved runs of 101 proofs; the median of the runs' medians, and their range, in ms
        exe = {v: build(v) for v in variants}; runs = [{v: json.loads(run(exe[v], "time", "101").stdout) for v in variants} for _ in range(7)]
        for v in variants:
            column = lambda k: [r[v][k] for r in runs]; assert set(column("bytes")) == {parameters(v)["bytes"]}
            print(v, json.dumps({k: statistics.median(column(k)) for k in runs[0][v]}))
            print(v+"-range", json.dumps({k: [min(column(k)), max(column(k))] for k in ("prove", "verify")}))
    else:
        for v in variants:
            if mode == "test": out = run(build(v, "test", flags=SEEDED), "test", "7" if "shake" in v else "1")
            elif mode == "sanitize": out = run(build(v, "sanitize", flags=SEEDED+"-O0 -g -fsanitize=address,undefined -fno-sanitize-recover=all"), "test", "499")
            else: out = taint(v)
            print(f"{mode} {v}:", out if mode == "taint" else out.stdout, end="", flush=True)
