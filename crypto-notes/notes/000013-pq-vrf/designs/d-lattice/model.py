"""Sizes, rates and lattice instances of a parameter set of the lattice VRF (params.json). calc.py prints them."""
import sys, os, json, math, functools, numpy as np
from math import log2, sqrt, exp, pi, log
from types import SimpleNamespace
from scipy.special import ndtr
from scipy.optimize import brentq, minimize_scalar
from scipy.stats import binom
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE + "/../../model")
import lattice as L
HINT = np.round(65536*ndtr(-(np.arange(32) + .5)/8))/65536
def load(): return json.load(open(HERE + "/params.json"))
def excess(a): return 2*a*sqrt(2*pi)*exp(1/(2*a*a))*sum(exp(-(pi*a*n)**2/2) for n in (1, 3, 5))     # mu - 1 of Lemma 5
def norm_tail(p, alpha):
    """Chernoff bound (log2) on the chance that a key's move is longer than 1/alpha."""
    room = p.v/alpha**2 - p.kappa - p.weight
    f = lambda t: sum(256*n*(l + 1)*log((1 + 2*exp(t/(1 + k*k)))/3) for n, (_, _, l, k, _) in zip(p.ranks[1:], p.layers)) - t*room
    return minimize_scalar(f, bounds=(0, 60), method="bounded").fun/log(2)
def gauss(var, bound, odd=1.):
    """Mean and variance of one symbol's code length given the bound, and the chance of the bound."""
    x = np.arange(-600, 601); r = np.exp(-x*x/2/var); w = r*odd**(x % 2); ok = abs(x) <= bound
    f = 1 + np.floor((65536 - ok.sum())*r[ok]/r[ok].sum()); f[bound] += 65536 - f.sum(); c = 16 - np.log2(f); pr = w[ok]/w[ok].sum()
    return pr @ c, pr @ c**2 - (pr @ c)**2, w[ok].sum()/w.sum()
def hint(sigma, step, W, block=1):
    """Mean and mean square of one floor's code length, and the chance that no hint reaches. block > 1 takes the worst of each block."""
    r = np.arange(W//2 if W < 2**15 else 2**14); x = ndtr(-(r//block*block + .5)/sigma); n = 32*step; f = HINT[r[:n]//step]
    return [2/W*(x[:n] @ (-np.log2(f))**e + (1 - x[:n]) @ (-np.log2(1 - f))**e) for e in (1, 2)] + [2/W*x[n:].sum()]
def derive(P):
    p = SimpleNamespace(**P); o = SimpleNamespace(); T, n0, mu = p.T, 256*p.ranks[0], 1 + 2.**-p.mu
    o.alpha = brentq(lambda a: excess(a) - (mu - 1), .8, 3); o.badkey = norm_tail(p, o.alpha); o.walk = ((1 + 1/mu)/2)**T
    c, z = gauss(p.v/p.kappa, 8, 1/mu), gauss(p.v, p.Z); o.bounds = c[2]**T*z[2]**n0
    def hints(block): return [256*n*(l*np.array(hint(sqrt(p.v*(1 + k*k)), w, 2**(e - b), block)) + hint(sqrt(p.v*(1 + k*k)), w, 2**(b*l), block))
                              for n, (e, b, l, k, w) in zip(p.ranks[1:], p.layers)]
    h = hints(1); o.parts = dict(c=T*c[0]/8, z=n0*z[0]/8, hints1=h[0][0]/8, hints2=h[1][0]/8); var = T*c[1] + n0*z[1]
    o.mean = sum(o.parts.values()) + 2; o.sd = sqrt(var + h[0][1] + h[1][1])/8; o.fits = ndtr((p.body - o.mean)/o.sd); o.bounds *= exp(-h[0][2] - h[1][2])
    D, top = 2**p.delta, p.q >> p.delta; outs = [p.ranks[2]]*(len(p.radices) - 1) + [p.ranks[3]]
    o.per_odd = sum(512*n*(r/D + 1/top) for n, r in zip(outs, p.radices)) + 512*p.bind/D + p.m*2.**-p.g + 2.**-20
    o.guard = ((1 + exp(-o.per_odd))/2)**T; o.attempts = 1/(o.walk*o.bounds*o.guard*o.fits)
    h = hints(4); gap = 8*p.body - T*c[0] - n0*z[0] - h[0][0] - h[1][0] - 16; V = var + h[0][1] + h[1][1]; H = T//2 + round(1.25*sqrt(T))
    o.cantelli = V/(V + max(gap, 0)**2); o.H = H; o.good = c[2]**T*z[2]**n0*(1 - o.cantelli - h[0][2] - h[1][2]) - binom.sf(H, T, .5)
    o.proved = o.walk*o.good*(1 - H*o.per_odd)                                                        # Theorem 3
    o.nmax = (p.places - 2)*p.m//8; one = lambda n: min(1, 45045*(2**(p.g + 1) + 1)*2.**(p.bits - 8*n/p.m))
    o.longer = lambda n: 1 if one(n) == 1 else -math.expm1(p.m*math.log1p(-one(n))); o.claim = sum(o.longer(n) for n in range(o.nmax)); o.gap = log2(p.m*one(o.nmax))
    o.proof = p.body + o.claim; qb = p.q.bit_length(); X = 30*top
    o.key = dict(masked=sum(32*n*l*e for n, (e, _, l, _, _) in zip(p.ranks[1:], p.layers)), fan=32*qb*p.ranks[2]*sum(p.radices[:-1]), k=32*qb*p.ranks[3]*p.radices[-1], bind=32*qb*p.bind)
    o.pk = sum(o.key.values()); o.row = 1 + 256*log2((60*D + 35*X)/p.q); o.bad = 32*p.body + 2*log2(T) + p.bind*o.row
    o.floors = [256*n*(l + 1) for n, (_, _, l, _, _) in zip(p.ranks[1:], p.layers)]; o.draws = T + n0 + 2*sum(o.floors)
    o.conv = max(log2(4.1) - 2*pi*pi*p.v/(1 + k*k)/log(2) for _, _, _, k, _ in p.layers)
    o.sampler = log2(o.draws*13.5*sqrt(p.v)*2.**-127 + sum(o.floors)*2**o.conv + T*2**-111.6)
    o.samples = lambda rho: (256*p.ranks[3] + p.m)*rho + 8*T
    o.noise = lambda rho: sqrt(2*(T + 24)*log(2)*(o.samples(rho)/3 + 256*p.ranks[3])); step = 8/p.m
    o.fragile = lambda rho, B: log2(sum(min(1, p.m*one(n - 1))*p.m*2*(B + 1)*2.**(step*n - rho) for n in range(1, o.nmax + 1)))
    return o
def instances(P):
    p = SimpleNamespace(**P); t = L.ternary(); r = p.ranks; (e1, _, l1, _, _), (e2, _, l2, _, _) = p.layers
    a = {"s0": (r[0], 2**e1, L.sparse(p.weight), r[1]*l1), "s1": (r[1], 2**e2, t, r[2]*l2), "s2-s5": (r[2], p.q, t, max(r[3]*p.radices[-1], r[2]*max(p.radices))),
         "k": (r[3], 2**p.rho, t, derive(P).samples(p.rho) + p.bind)}
    return {name: (n, q, m, L.mlwe(256, n, q, s, t, m)) for name, (n, q, s, m) in a.items()}
def tune(P, slack=2.):
    """Choose v, kappa, the masks' multipliers and the body's length for a given shape."""
    alpha = brentq(lambda a: excess(a) - 2.**-P["mu"], .8, 3); vc = brentq(lambda v: gauss(v, 8)[2]**P["T"] - .92, 3, 9); best = None
    for k1 in range(4, 13):
        for k2 in range(8, 22):
            def make(v): return dict(P, v=v, kappa=round(v/vc), Z=round(5*sqrt(v)), layers=[[*x[:3], k, 4*round(sqrt(v*(1 + k*k))/32)] for x, k in zip(P["layers"], (k1, k2))])
            Q = make(math.ceil(brentq(lambda v: norm_tail(SimpleNamespace(**make(v)), alpha) + 128, 100, 9000, xtol=.2)))
            while norm_tail(SimpleNamespace(**Q), alpha) > -128: Q = make(Q["v"] + 1)
            if any(64*w > 2**min(e - b, b*l) for e, b, l, _, w in Q["layers"]): continue
            o = derive(Q)
            if o.conv < -122 and (best is None or o.mean < best[0]): best = o.mean, dict(Q, body=math.ceil(o.mean + slack*o.sd))
    if best is None: return None
    Q = best[1]; Q["bind"] = math.ceil((32*Q["body"] + 4*Q["T"])/-derive(Q).row); return Q
