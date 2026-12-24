"""Prints the lattice VRF's instances for lattice.md, and checks the two hybrids of lattice.py on them.
Lines that begin with > are quoted in lattice.md."""
import sys
from math import log2, pi, e, sqrt, log, inf
from pathlib import Path
import numpy as np, lattice as L
from scipy import stats, special as sp
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "designs/d-lattice"))
import model as design

sets = design.load(); three = lambda form, xs: "%s, %s and %s" % tuple(form % x for x in xs)
for name, (rank, q, m, x) in zip(("s_0", "s_1", "s_2 to s_5", "k"), design.instances(sets["1"]).values()):
    print(f"| {name} | {rank} | {log2(q):.0f} | {m:,} | {x.beta} | {x.margin(1):.1f} | {x.binding(1).replace('_', ' ')} |")
first = [(P["cat"], P["weight"], *design.instances(P)["s0"]) for P in sets.values()]  # the first secret of each set has the least margin
bkw = [(min(v[3].other["bkw"]["bits"] for v in design.instances(P).values()), L.GATES[P["cat"]]) for P in sets.values()]
print("> margins of", three("%.0f", [x - g for x, g in bkw]), "bits"); print("> leaves", three("%.0f", [.9*x - g for x, g in bkw]), "bits", flush=True)

def hybrid(n, h, ratio, ring, top):
    "Guess k coordinates of weight at most w; decode by Babai, meet-in-the-middle or a slicer. Explicit profiles. ratio is log2(q / noise)."
    best = inf
    for k in range(0, 120, 2):
        ws = np.arange(k + 1); size = np.log2(np.cumsum(sp.comb(k, ws)*2.**ws)); hit = np.log2(np.cumsum(stats.hypergeom.pmf(ws, n, h, k)) + 1e-300)
        vol = (n - k)*(ratio + log2(h/n)/2)
        for b in range(top - 70, top + 2):
            ld = log2((pi*b)**(1/b)*b/2/pi/e)/(2*b - 2); d = int(sqrt(vol/ld)); gs = ratio - vol/d + ld*(2*np.arange(d) - d + 1); r = 2**gs/sqrt(2)
            bab = np.log2(sp.erf(r/2)); mitm = np.log2(sp.erf(r) + np.expm1(-r*r)/r/sqrt(pi)).sum(); i = np.arange(1, d + 1)
            eta = 40 + int(((np.cumsum(gs) + sp.gammaln(i/2 + 1)/log(2))/i - log2(pi)/2 >= np.log2(i)/2)[39:].argmax())
            for work, p in ((size, bab.sum()), (size/2, mitm), (np.maximum(.292*eta, size + .234*eta), bab[eta:].sum())):
                best = min(best, np.logaddexp2(.292*b + np.maximum(0, -hit - p - log2(ring)), work - hit - p).min())
    return best

def grid(n, q, s, err, m, top):
    "The formula for the dual hybrid at every block size and every number of guessed coordinates."
    s = L._resolve(s, n, q); inst = (n, log2(q), n, log2(s.sigma), m, log2(err.sigma))
    return min(c.min() for k in range(0, 300, 20) for c in L._dual_hybrid_cost(inst, 256, *L._guesses(s, n, np.arange(k, k + 20.)), np.arange(top - 150., top)[None]).values())

primal, dual = [], []
for (cat, h, rank, q, m, x), k, eta in zip(first, (2, 3, 4), (3, 2, 2)):
    t, b = L.ternary(), L.binomial(eta)
    primal.append(hybrid(256*rank, h, log2(q/t.sigma), 256, x.beta) - x.lattice["primal_hybrid"]["bits"])
    dual.append(grid(256*rank, q, L.sparse(h), t, 256*m, x.beta) - grid(256*k, 3329, b, b, 256*(k + 1), L.reference(cat).beta))
    print(f"category {cat}, s_0: primal hybrid, recount minus lattice.py {primal[-1]:+.2f}; margin of the dual hybrid {x.margin(cat):.2f}, on full grids {dual[-1]:.2f}", flush=True)
print("> agrees within %.1f bits" % (np.ceil(10*max(map(abs, primal)))/10)); print("> gives margins of", three("%.1f", dual), "bits")

src = open(L.__file__).read(); src = src[src.index("def _dual_hybrid_cost"):src.index("def _optimise")]
exec(src.replace("C_SIEVE * b", "(C_SIEVE * b + 18)"), vars(L)); L.reference.cache_clear()  # a sieve step now costs 2^18 list entries
cost = lambda x: x.lattice["dual_hybrid"]["bits"]
print("> moves these margins to", three("%.1f", [cost(design.instances(P)["s0"][3]) - cost(L.reference(P["cat"])) for P in sets.values()]), "bits")
