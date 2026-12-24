"""Measured rates against Lemmas 1, 2 and 5 and step 6 of Theorem 4, and the constants at full size."""
import itertools, mpmath as mp
from fo import *
from math import log2, log, pi, e as EU, comb
from scipy.spatial import cKDTree
from scipy.stats import binom
from scipy.special import logsumexp
from sympy import isprime
rng = np.random.default_rng(4)

print('Lemma 1, exactly, for every ideal of Z_257[X]/(X^4+1) with its shortest element. In degree d the bound is ((2E + dX)/q)^d.')
q = 257; roots = [r for r in range(q) if pow(r, 4, q) == q-1]; box = np.indices((41,)*4).reshape(4, -1).T - 20; size = abs(box).max(1)
zero = box @ np.array([[pow(r, i, q) for r in roots] for i in range(4)]) % q == 0; naive = lemma = 0
for k in 0, 1, 2:
    for S in itertools.combinations(range(4), k):
        inside = size[zero[:,list(S)].all(1)]; X = inside[inside > 0].min()
        for E in range(1, 21):
            pr = (inside <= E).sum()/q**(4-k); naive = max(naive, pr/((2*E+1)/q)**4); lemma = max(lemma, pr/((2*E+4*X)/q)**4)
print(f'  (ideals of at most two slots) worst ratio to the uniform guess {naive:.0f}; to the lemma {lemma:.2f}')

print('Lemma 2: 225 responses under random key bytes. The owner picks t_7 after A_7, to fit two different keys.')
R = np.array(list(itertools.product(*[(-1,0,1)]*2, *[range(-2,3)]*2))); c = R[:,:2]
for p0, n in (512, 500), (1024, 1500), (2048, 4000):
    p = next(p for p in range(p0, 2*p0) if isprime(p*4*p0+1)); P = NS(d=2, T=2, n=[1,3,4], st=[(2**12,4,4)], rad=[2], q=p*4*p0+1, D=4*p0, rows=2); hit = 0
    for _ in range(n):
        A = toykey(P, rng)[0]; t = [rng.integers(m, size=(r,2)) for m, r, _ in shapes(P)]
        z = stretch(P, A, t, c, R[:,None,2:], lambda i, k, u, W: u//W)
        zs = fan(P, A, t, c, z)[0].reshape(-1, 2, 8)
        u = np.concatenate([(zs[c[:,j] == a+1, j][:,None] - zs[c[:,j] == a, j]).reshape(-1, 8) for j in (0,1) for a in (-1,0)])
        u = u[np.unique(u @ rng.integers(2**62, size=8), return_index=True)[1]]
        hit += len(cKDTree(mul(A[-1], u.reshape(-1,4,2), P.q).reshape(-1,4), boxsize=P.q, balanced_tree=False).query_pairs(2*P.D-2, p=np.inf)) > 0
    print(f'  p = {p}: {hit} of {n} = {hit/n:.4f}; bound {4*225**4*((4*P.D+4*p)/P.q)**4:.3g}', flush=True)
print('  full size: 2^%.1f' % (14 + 4*6816 + 8*(1 + 256*log2((60*2**25 + 35*30*(CAT1.q >> 25))/CAT1.q))))
slots = int(256*log2(16*30*(CAT1.q >> 25))/log2(CAT1.q))      # an ideal of index q^slots has no element below q^(slots/256)/16
row = 256*log2((32*30*2**25 + CAT1.q**(slots/256))/CAT1.q); print(f'  by plain packing: 2^{row:.0f} a row, {14 + 4*6816 + 8*row:.0f} bits short of binding')

print('Lemma 5 at full size')
mp.mp.prec = 300; S = 1450*26*101; N0 = (230+512)*26*101
def odds(I, N):
    g = lambda s: sum((-1)**(n+1)*mp.exp(-mp.mpf(n*n*N + 2*s*n*abs(I))/2/S) for n in range(1, 25))
    a = g(1); b = g(-1) if -N <= I < N else 1-a; return (a, b) if I >= 0 else (b, a)          # up, down
lo, hi = N0, 2*N0
while hi-lo > 1: m = (lo+hi)//2; lo, hi = (m, hi) if sum(odds(-m, m)) <= 1 + mp.mpf(2)**-7 else (lo, m)
a = np.arange(7169); b = np.logaddexp.accumulate(binom.logpmf(np.arange(11521), 11520, 2/3)[::-1])[::-1]; need = (lo-N0-101*a)//26 + 1; ok = need <= 11520
print(f'  alpha {(S/lo)**.5:.5f}; a key is long with chance 2^{logsumexp(binom.logpmf(a[ok], 7168, 2/3) + b[need[ok].clip(0)])/log(2):.1f}')
worst = top = 0
for N in lo, N0 + 101*4779 + 26*7680, N0:
    rho = lambda I: mp.exp(-mp.mpf(I)**2/2/N/S)
    for I in [k*N + d for k in range(-4, 5) for d in (-1,0,1)] + rng.integers(-8*N, 8*N, 300).tolist():
        worst = max(worst, abs((rho(I-N)*odds(I-N, N)[0] + rho(I+N)*odds(I+N, N)[1])/rho(I) - 1)); top = max(top, sum(odds(I, N))); assert min(odds(I, N)) >= 0
print(f'  inflow against the target weight: relative error 2^{float(mp.log(worst, 2)):.0f}; largest away + back {float(top):.7f}')

print('Step 6 of Theorem 4, run as a program on real samples (four scalars, 16 unknowns)')
def fragile(P, E):                                # the sum over lengths, as in the proof
    reach = lambda pl: min(1, 4*P.J*(2*P.G+1)*2.**(P.beta-pl+2))
    return sum((reach(pl) - reach(pl+2))*min(1, 8*E*2.**(pl-P.lQ)) for pl in range(2, P.lQ, 2)) + reach(P.lQ)
P = NS(J=3, G=4, beta=2, lQ=38); Q = 2**38; Q1 = 257*2**22; M = 2400; k = rng.integers(-1, 2, 16)
a = rng.integers(Q1, size=(M,4,16)); smp = np.concatenate([a, (a @ k + rng.integers(-1, 2, (M,4)))[:,:,None] % Q1], 2).reshape(M, -1).astype(float)
def claim(w):
    U = np.zeros(len(w), int)
    for u in 4**np.arange(1, 19): U[clear(P, w//u*u + u//2, u).all(1)] = u
    return U[:,None], w//U.clip(1)[:,None]
E = 8*(M/3)**.5*Q/Q1; n = frag = diff = miss = 0
for _ in range(100):
    x = np.floor((rng.integers(2, size=(4000,M), dtype='u1') @ smp % Q1 + rng.random((4000,68)) - .5)*Q/Q1).astype(int).reshape(-1,4,17) % Q
    (U, c), (U1, c1) = claim(x[:,:,16]), claim(x[:,:,:16] @ k % Q); r = x[:,:,16] % U.clip(1)
    f = (np.minimum(r, U-r) <= E).any(1); d = ((U != U1) | (c != c1)).any(1); n += 4000; frag += f.sum(); diff += d.sum(); miss += (d & ~f).sum()
print(f'  inputs {n}: wrong claim {diff/n:.5f}, fragile {frag/n:.5f}, bound {fragile(P, E):.5f}; wrong and not flagged {miss}')
print(f'  full size: 2^{log2(fragile(CAT1, 2**21.5)):.1f}')

print('The textbook primal estimate of 2016, and the textbook Arora-Ge count for ternary noise')
def block(n, lq, ss, se, m):
    ms = np.arange(1, min(m, 2*n)+1); d = n+ms+1
    for b in range(100, 2000):
        ld = log2((pi*b)**(1/b)*b/2/pi/EU)/2/(b-1)
        if (log2(se*b**.5) <= (2*b-d)*ld + (ms*lq + n*log2(se/ss))/d).any(): return b
def ag(n, m):
    D = next(D for D in range(3, n) if sum((-1)**i*comb(m, i)*comb(n+D-3*i-1, D-3*i) for i in range(D//3+1)) <= 0); return log2(comb(n+D, D))
T = (2/3)**.5; print('  ML-KEM-512', block(512, log2(3329), 1.5**.5, 1.5**.5, 512))
for name, n, lq, m in ('s_0', 768, 15, 24*256), ('s_1', 1024, 20, 36*256), ('s_2..s_5', 2304, 48, 72*256), ('k', 9216, 192, 2048 + 4*1771264):
    print(f'  {name}: block {block(n, lq, T, T, m)}; monomials 2^{ag(n, m):.0f}')
pl = 67.5 + 64 - log2(9216/4); print(f'  the 2,304 longest of 2^64 claims have about {pl:.0f} places or more; at 132 places the block is {block(9216, 132, T, 12**-.5, 10**6)}')

print('The whole walk, summed over all its paths, under the key of outsider.py')
P = NS(d=8, T=8, n=[1,1,1,1,2], st=[(2**9,4,3),(2**11,8,2)], rad=[4,2], q=786433, D=1024, rows=1); _, _, s, e = toykey(P, np.random.default_rng(3))
V = np.concatenate([np.eye(1, 8, dtype=int), s[0], e[0], s[1], e[1], s[2]]); wt = np.array([20, 5] + [1]*7)[:,None]; N = int((wt*V*V).sum()); S = mp.mpf(N)/0.69
import functools; odds = functools.cache(odds); rho = lambda y: mp.exp(-int((wt*y*y).sum())/S/2)
def inflow(y, todo):
    if not todo: return rho(y)
    v = shift(V, todo[-1]); I = int((wt*y*v).sum())
    return inflow(y-v, todo[:-1])*odds(I-N, N)[0] + inflow(y+v, todo[:-1])*odds(I+N, N)[1]
ends = np.rint(rng.normal(size=(1000,9,8))*(float(S)/wt)**.5).astype(int)
print('  1,000 end states: largest relative error 2^%.0f' % float(mp.log(max(abs(inflow(y, np.flatnonzero(y[0] & 1).tolist())/rho(y) - 1) for y in ends), 2)))

import re; z = lambda f: np.array(re.findall(r'z = (\S+)', open(f).read())[:10], float)
print('The two runs of outsider.py, pooled: largest |z| %.1f' % (abs(z('outsider.out') + z('outsider-again.out')).max()/2**.5))
