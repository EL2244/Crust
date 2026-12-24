"""Sizes, constants and lattice levels of the lattice VRF, from SPEC.md and proofs.md. The levels are those of model/lattice.py."""
import sys, warnings; sys.dont_write_bytecode = True; warnings.simplefilter("ignore"); sys.path.insert(0, "../../model")
import lattice as L, sympy
from indep import *
from math import log2, sqrt, exp, pi
from scipy.stats import binom
from scipy.optimize import brentq
lv = lambda e, c: f"{e.beta}/{e.margin(c):.1f} {e.binding(c)}"
for name, P in SETS.items():
    s = NS(**P); p = (s.q-1)//s.D; assert sympy.isprime(s.q) and s.q % (4*s.D) == 1; mu = 1 + 2.**-s.mu
    R = [x*n for x, n in zip([l[2] for l in s.lay] + s.rad, s.n[1:])] + [s.rows]; key = sum(32*r*b for r, b in zip(R, [l[0] for l in s.lay] + [s.q.bit_length()]*5))
    un = lambda n: 1 - (1 - min(1, 2*J*s.G*mp.mpf(2)**(s.beta - 8*n//s.m)))**s.m; claim = float(sum(un(n) for n in range(s.most)))
    nm = [256*(R[i] + s.n[i+1]) for i in (0, 1)]; La = [1 + l*l for l in s.lam]
    def worst(a):                                   # greatest away + back, found directly and not by Poisson summation
        n = np.arange(-40, 41); return max(1 - ((-1.)**n*np.exp(-(n*n + 2*n*t)/2/a/a)).sum() for t in np.linspace(0, 1, 41))
    al = brentq(lambda a: worst(a) - mu, .8, 2); room = s.var/al**2 - s.kap - s.wt; b = np.arange(nm[1] + 1)
    long = log2(binom.pmf(b, nm[1], 2/3) @ binom.sf(np.floor((room - b/La[1])*La[0]), nm[0], 2/3))
    print(f"{name}: proof {s.body + claim:.2f} (at most {s.body + s.most}), key {key}, gap 2^{float(mp.log(un(s.most), 2)):.1f}, alpha {al:.5f}, long key (exact) 2^{long:.1f}, Lemma 2 2^{2*log2(s.T) + 32*s.body + s.rows*(1 + 256*log2((60*s.D + 1050*p)/s.q)):.0f}")
    def cos(i, X): e, B, l = s.lay[i]; g = 4 << X.bit_length(); return -256*R[i]*log2(-(-(2**e//B + 64*s.step[i])//g)*g/2**e)
    print(f"   Theorem 5 needs {8*s.body + 76} bits; has {cos(0, 2*s.Z):.0f}, {cos(1, 3*s.lay[0][1]**s.lay[0][2]):.0f}, {min(16*R[2], 64*s.rows)*log2(p/2):.0f}; Lemma 7 dimension {256 - int(256*log2(16*p)/log2(s.q))}")
    att = (s.T*len(tails(mp.mpf(s.var)/4/s.kap)) + (256*s.n[0] + 2*sum(nm))*(1 + len(tails(mp.mpf(s.var)))))*2.**-127 + s.T*2**-111.6 + sum(n*2.1*exp(-2*pi*pi*s.var/l) for n, l in zip(nm, La)); t = L.ternary()
    for rho in ((200, 188) if s.cat == 5 else (192, 180))[:2 if name in "135" else 0]:
        M = (256*s.n[6] + s.m)*rho + 8*s.T; E = sqrt(2*(M/3 + 256*s.n[6]/12)*(s.T + 25)*math.log(2)) + 256*s.n[6]*2.**(rho - s.lQ)
        fr = sum(un(n-1)*min(1, 2*s.m*E*2.**(8*n//s.m - rho)) for n in range(1, s.most+1))
        print(f"   Q' = 2^{rho}: M {M}, fragile 2^{float(mp.log(fr, 2)):.1f}, attempt 2^{log2(att):.1f}; k:", lv(L.mlwe(256, s.n[6], 2**rho, t, t, M + s.rows), s.cat))
    inst = [(s.n[0], 2**s.lay[0][0], L.sparse(s.wt), R[0]), (s.n[1], 2**s.lay[1][0], t, R[1]), (s.n[2], s.q, t, R[5])]
    print("   layers:", [lv(L.mlwe(256, n, q, d, t, m), s.cat) for n, q, d, m in inst], flush=True)
    if name in ("1", "bare"): print("   first layer:", {k: round(v, 1) for k, v in L.mlwe(256, *inst[0][:3], t, R[0]).margins(1).items()})
    if name in ("1", "3", "5", "bare"):             # many keys under one matrix, approximated by a larger ring degree
        for u in 0, 16, 32, 48, 64: print(f"   one of 2^{u} keys:", [lv(L.lwe(256*n, q, d, t, 256*m, ring_degree=256 << u), s.cat) for n, q, d, m in inst], flush=True)
print(f"BLISS, deviation 215: {log2(215*sqrt(2*pi*math.e)):.1f} bits a coefficient. Key over ML-DSA-44's: {323328/1312:.0f}")
