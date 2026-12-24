"""Experiments on the doubtful steps. The output is kept in toy.out."""
import copy, itertools, math, os, random
import numpy as np
from collections import Counter
from fractions import Fraction
from scipy.stats import chisquare
import ref, walk
random.seed(1); rng = np.random.default_rng(1); os.urandom = random.Random(2).randbytes

# 1. The law.
def law(d, inner, sinks, steps):
    """Hill-climb over graphs for the most sinks that can each be isolated by deleting d nodes."""
    n = inner + sinks; cuts = [sum(1 << v for v in c) for r in range(d+1) for c in itertools.combinations(range(1, n), r)]
    def score(g):
        ok = 0
        for c in cuts:
            r = 1
            for u in range(inner):
                if r >> u & 1: r |= g[u] & ~c
            r >>= inner
            if r & (r-1) == 0: ok |= r
        return bin(ok).count("1")
    g = [0]*inner; cur = best = 0
    for _ in range(steps):
        h = g[:]
        for _ in range(random.randint(1, 2)):
            u = random.randrange(inner); h[u] = sum(1 << v for v in random.sample(range(u+1, n), random.randint(1, 3)))
        s = score(h)
        if s >= cur or random.random() < .002: g, cur = h, s; best = max(best, s)
    return best
for d, a, b, s in ((1, 5, 4, 20000), (2, 8, 6, 40000), (3, 11, 10, 25000)):
    best = law(d, a, b, s); print(f"1. isolation with {d} deleted nodes: best graph found has {best} sinks, bound {2**d}", flush=True); assert best <= 2**d

# 2. The lottery's candidates against independent trials: all patterns in a window of 8 slots with 4 secrets.
p, runs, ideal = 0.3, 40000, Counter()
for bits in itertools.product((0, 1), repeat=8): ideal[tuple(t for t in range(8) if bits[t])[:4]] += p**sum(bits)*(1-p)**(8-sum(bits))
for e in (1, 2, 8):
    lot = ref.Lottery(8, 4, e, cap=Fraction(3, 10), slots=8); key = lot.keygen(); seen = Counter(); extra = 0
    for run in range(runs):
        beacon = ref.beacons(); c = lot.candidates(key, bytes(32), beacon); seen[tuple(x[0] for x in c)] += 1
        if run < 500: extra += {(t, i) for t in range(8) for i in range(4) if lot.verify(key.pk, bytes(32), beacon, t, key.prove(i))} != {x[:2] for x in c}
    pv = chisquare([seen[k] for k in ideal], [runs*ideal[k] for k in ideal]).pvalue
    print(f"2. lottery, {e} slots a beacon: {len(ideal)} patterns, p-value {pv:.2f}; accepted tickets differ from the schedule in {extra} of 500 runs", flush=True); assert pv > 1e-3 and not extra

# 3. A thief takes the signer's state at slot 1,600 and signs for every slot of two windows.
s = ref.Signer(1024, 8, 2048); s.advance(1500); s.sign(b"pk", 1500, b"block"); s.advance(1600); ok = []
for t in range(2048):
    thief = copy.deepcopy(s); thief.advance(max(t, 1600))
    ok.append(ref.signature_root(b"pk", s.rho, 1024, 8, t, b"forged", thief.sign(b"pk", t, b"forged"), 2048) == s.tree.root)
print(f"3. theft: accepted for {sum(ok[:1600])} of 1,600 past slots and {sum(ok[1600:])} of 448 later ones", flush=True); assert not any(ok[:1600]) and all(ok[1600:])

# 4. Forking a self-salting chain of n-bit values. F is the step, and G the step after it.
def oracle(n):
    k = np.uint64(random.getrandbits(64))
    def f(a, b):
        z = (np.atleast_1d(a).astype(np.uint64) << np.uint64(32) | np.atleast_1d(b).astype(np.uint64)) + k
        for c in (0xbf58476d1ce4e5b9, 0x94d049bb133111eb, 0xff51afd7ed558ccd): z = (z ^ z >> np.uint64(31))*np.uint64(c)   # the multipliers of SplitMix64, and the first of MurmurHash3's finalizer
        return (z >> np.uint64(64 - n)).astype(np.int64)
    return f
def multi(v, t):
    """The indices of the first t-fold collision in v."""
    o = np.argsort(v, kind="stable"); i = np.flatnonzero(v[o][t-1:] == v[o][:len(v)-t+1])
    if len(i): i = i[np.argmin(o[i+t-1])]; return o[i:i+t]
def last_fork(n): return multi(oracle(n)(0, np.arange(8 << n//2)), 2)[-1]
def fork_first(n):
    """Fork, and then search for a next value on either branch."""
    cost, A = 0, np.arange(1 << n)
    while True:
        F, G = oracle(n), oracle(n); b = multi(F(0, A[:8 << n//2]), 2); cost += b[-1]
        hit = np.flatnonzero(np.concatenate([G(x, A) for x in b]) == 0)
        if len(hit): return cost + hit[0]
        cost += 2 << n
def continue_first(n, t):
    """Make t continuations share one salt, and then search for a second preimage of any."""
    cost, A = 0, np.arange(1 << n)
    while True:
        F, G = oracle(n), oracle(n); a = G(A, 0); b = multi(a, t); cost += b[-1] + t
        z = F(a[b[0]], A); hit = np.flatnonzero(np.isin(z, z[b]) & ~np.isin(A, b))
        if len(hit): return cost + hit[0]
        cost += 1 << n
for n in (12, 16, 20):
    m = lambda f, *a: math.log2(np.mean([f(n, *a) for _ in range(40)]))
    best = min((m(continue_first, t), t) for t in (3, 4, 5))
    print(f"4. self-salting chain, {n} bits: fork of the last value 2^{m(last_fork):.1f}; fork that continues 2^{m(fork_first):.1f} forking first, 2^{best[0]:.1f} with {best[1]} targets", flush=True)

# 5. The secret walk: a real adaptive attacker, the process that bounds every attacker, and walk.py.
Q, t, q = 8, 64, 4096
def attack(k):
    a = rng.integers(0, t, (q, k)); known = np.zeros((k, t), bool); free = np.ones(q, bool); col = np.arange(k)
    for step in range(Q+1):
        depth = np.where(free, np.cumprod(known[col, a], 1).sum(1), -1)
        if depth.max() == k: return True
        if step == Q: return False
        c = np.bincount(depth[free]*t + a[free, depth[free]], minlength=k*t)       # only the first unknown index is read
        j, b = divmod(int(np.argmax((c-1)*np.repeat((t/Q)**col, t))), t)
        i = np.flatnonzero((depth == j) & (a[:, j] == b))[0]; known[col, a[i]] = True; free[i] = False
def G(m):
    load = np.bincount(rng.integers(0, t, m), minlength=t); blind = rng.integers(0, t, Q); best = 0
    for c in range(Q+1):
        l = load.copy(); l[blind[:Q-c]] = 0; best = max(best, m - l.sum() + np.maximum(np.sort(l)[::-1][:c]-1, 0).sum())
    return best
def process(k):
    m = q
    for _ in range(k): m = G(m) if m else 0
    return m > 0
for k, g, V in walk.curves(Q, t, 12):
    if k >= 5: print(f"5. walk with Q={Q}, t={t}, q={q}, k={k}: q(Q/t)^k = {q*(Q/t)**k:.4f}, attack {np.mean([attack(k) for _ in range(3000)]):.4f}, process {np.mean([process(k) for _ in range(3000)]):.4f}, bound {V[-1]:.4f}", flush=True)
    if k == 8: break
