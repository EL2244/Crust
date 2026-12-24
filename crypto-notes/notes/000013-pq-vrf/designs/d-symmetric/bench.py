#!/usr/bin/env python3
"""Builds and times lean.c. bench.json holds the measured points.
  python3 bench.py        repeats every point, and fails if a size differs or a time is off by a factor of ten
  python3 bench.py keep   repeats every point and keeps its fastest run, as model/timings.md advises
'prove' includes the evaluation: the lowest of three medians without grinding, plus the mean cost of grinding."""
import json, os, struct, subprocess, sys
sys.dont_write_bytecode = True
from crtmask import dot, gadget
HERE = os.path.dirname(os.path.abspath(__file__)); TMP = HERE+"/build"
FLAGS = {"ascon": (1,)}         # under any other name, only the proof system runs
CC = os.environ.get("CC", "clang")
BUILD = [CC, "-O3", "-march=native", "-mprefer-vector-width=512", "-fno-strict-aliasing", "-w"]

def run(name, bits, degree, depths, com, reps, flips):
    os.makedirs(TMP, exist_ok=True)
    exe, table = f"{TMP}/{name}-{bits}-{degree}-{CC}", f"{TMP}/gadget-{len(depths)}-{sum(depths)}-{com}"
    if not os.path.exists(exe) or os.path.getmtime(exe) < os.path.getmtime(HERE+"/lean.c"):
        subprocess.check_call(BUILD+[HERE+"/lean.c", "-o", exe] +
                              [f"-D{k}={v}" for k, v in zip(("ASCON", "WITNESS", "DEGREE"), FLAGS.get(name, (0,))+(bits, degree))])
    if not os.path.exists(table):
        G = gadget(depths); pad = lambda x, n: list(x)+[0]*(n-len(x))
        pull = lambda g: sum(dot(g, c) << r for r, c in enumerate(G["lift"]))
        ks = [G["M"]]+pad(G["lift"], 128)+[pull(1 << r) for r in range(128)]+pad(G["Wt"], 128)+G["f"]+[pull(g) for g in G["g"]]+G["W"]
        open(table, "wb").write(struct.pack("44I", 0, len(depths), sum(depths), com, *pad(depths, 20), *pad(G["mods"], 20)) +
                                b"".join(k.to_bytes(16, "little") for k in ks))
    return json.loads(subprocess.check_output([exe, table, str(reps), str(flips)]))

def measure(name, bits, degree, depths, com, ms):
    return cached(f"{name} l={bits} d={degree} tau={len(depths)} b={sum(depths)} com={com}",
                  lambda: run(name, bits, degree, depths, com, max(5, min(300, int(200/ms))), 1))
def cached(key, make):
    path = HERE+"/bench.json"; cache = json.load(open(path)) if os.path.exists(path) else {}
    if key not in cache or __name__ == "__main__":
        new = make()
        if key in cache and sys.argv[1:] != ["keep"]: return agree(key, cache[key], new)
        cache[key] = min(new, cache.get(key, new), key=lambda t: t["prove"])
        open(path, "w").write("{\n"+",\n".join(f"{json.dumps(k)}: {json.dumps(v)}" for k, v in cache.items())+"\n}\n")
    return cache[key]
def agree(key, old, new):
    near = all(old[t] < 10*new[t]+1e-3 and new[t] < 10*old[t]+1e-3 for t in ("keygen", "eval", "prove", "verify") if t in old)
    if not near or old.get("bytes") != new.get("bytes") or new.get("flips_accepted"): sys.exit(f"{key}: stored {old}, now {new}")
    print(f"{key}: {new['bytes']} B, times agree", flush=True)

if __name__ == "__main__":
    for key, t in json.load(open(HERE+"/bench.json")).items():
        name, *v = key.split(); v = [int(x.split("=")[1]) for x in v]
        l, d, tau, b, com = v; measure(name, l, d, [b//tau+(i < b % tau) for i in range(tau)], com, 2*t["prove"])
