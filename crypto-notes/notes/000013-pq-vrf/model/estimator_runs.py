"""python3 compare_estimator.py --list | PYTHONPATH=ESTIMATOR sage -python estimator_runs.py : runs the lattice estimator
(https://github.com/malb/lattice-estimator, commit 53da5982) on the listed instances, and writes estimator_runs.json.

The settings and the choice of attacks are those of note 000001 (code/calc/margins/_price_estimator.py), whose program made the
stored runs. An entry is [log2 cost, block size]; the stored entries for ML-KEM have no block size.
"""
import json
import sys
from math import log2
from multiprocessing import get_context
from pathlib import Path

from estimator import LWE, ND, RC
from estimator.reduction import MATZOV
from sage.all import ZZ

COST = {"rough": RC.ADPS16, "gates": RC.MATZOV, "quantum": MATZOV(nn="quantum")}


def distribution(word, n):
    kind, x = word.split(":")[0], int(word.split(":")[1])
    return ND.SparseTernary(x // 2, x // 2, n) if kind == "sparse" else ND.Uniform(-x, x) if kind == "interval" else ND.CenteredBinomial(x)


def attacks(key, setting):
    n, q, m, secret, error = key.split()
    p = LWE.Parameters(n=int(n), q=ZZ(q), Xs=distribution(secret, int(n)), Xe=distribution(error, int(n)), m=ZZ(m)).normalize()
    c = COST[setting]
    a = {"usvp": lambda: LWE.primal_usvp(p, red_cost_model=c, red_shape_model="gsa"),
         "dual_hybrid": lambda: LWE.dual_hybrid(p, red_cost_model=c)}
    if setting != "rough":
        a["bdd"] = lambda: LWE.primal_bdd(p, red_cost_model=c)
        a["dual"] = lambda: LWE.dual(p, red_cost_model=c)
    if setting != "rough" or p.Xs.stddev < 1.1:
        a["bdd_hybrid"] = lambda: LWE.primal_hybrid(p, mitm=False, babai=False, red_cost_model=c)
        a["bdd_mitm_hybrid"] = lambda: LWE.primal_hybrid(p, mitm=True, babai=True, red_cost_model=c)
    return a


def job(item):
    key, setting, name = item
    r = attacks(key, setting)[name]()
    return item, [round(float(r["rop"].log(2) if hasattr(r["rop"], "log") else log2(r["rop"])), 2), int(r["beta"])]


if __name__ == "__main__":
    jobs = [(key, s, a) for key in sys.stdin.read().splitlines() for s in COST for a in attacks(key, s)]
    server = get_context("forkserver")  # PARI fails in a process forked from a thread
    server.set_forkserver_preload(["sage.all", "estimator"])
    out = {}
    with server.Pool(maxtasksperchild=1) as pool:
        for (key, s, a), r in pool.imap(job, jobs):
            print(key, s, a, r, flush=True)
            out.setdefault(key, {}).setdefault(s, {})[a] = r
    # The cost of BKZ on a basis of one block, in bits, for each block size from 40.
    out["one block"] = {s: [round(float(COST[s](b, b).log(2)), 3) for b in range(40, 1001)] for s in ("gates", "quantum")}
    Path(__file__).with_suffix(".json").write_text("{\n" + ",\n".join("%s: %s" % (json.dumps(k), json.dumps(v)) for k, v in out.items()) + "\n}\n")
