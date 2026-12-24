"""Sizes, tails and constants from the descriptions in d-hash's README. It imports nothing from that folder, and reads only its tables.md."""
from mpmath import mp, mpf, binomial as B, log, sqrt, factorial, pi
import numpy as np
mp.dps = 120; lg = lambda x: float(log(x, 2)); p = mpf(1)/1000
ots = 16 + 2 + 16*16
recomputed = {"Merkle table | 2^20": 16+20*32, "Chain tree | 2^20": 32+10*32, "Chain | 2^20": 32, "Self-salting chain | 2^20": 136//8, "Audited Merkle table | 2^20": 16+20*16,
  "Spend-on-win lottery, one beacon | 2^20": 32, "Spend-on-win lottery, a beacon in each slot | 2^20": 32+3*32,
  "Spend-on-win lottery with a clocked signature | 2^20": 32+ots+(10+3)*16, "Chain tree with a signature in every slot | 2^20": 352+ots+10*16,
  "VRF inside a stock LMS signature | 2^20": 4+(4+32+34*32)+4+20*32, "One-input VRF | 2^20": 16+16*32+20*32, "Secret walk | 1,024": 14*(16+20*32)}
rows = open(str(__import__("pathlib").Path(__file__).resolve().parents[2]) + "/designs/d-hash/tables.md").readlines()
for k, b in recomputed.items(): listed = int(next(r for r in rows if r.startswith("| " + k)).split("|")[3].replace(",", "")); print(k.split(" |")[0] + ":", listed, b); assert listed == b
print("alternatives:", 32+9*32, 32+9*32+ots+4*16, 672+897+666)
pm = lambda n, k: B(n, k)*p**k*(1-p)**(n-k)
print("chain of 1,498 runs out: 2^%.2f" % lg(sum(pm(2**20, k) for k in range(1499, 2200))))
for w, m in ((2**20, 1498), (8192, 24), (4096, 16), (256, 6), (1024, 8)):
    print(f"window {w}, {m} secrets: forfeits 2^{lg(sum((k-m)*pm(w, k) for k in range(m+1, min(w, m+600)))/(w*p)):.2f}; in its last slot 2^{lg(sum(pm(w-1, k) for k in range(m, min(w, m+600)))):.2f}")
c = [1]
for _ in range(16): c = [sum(c[max(0, i-255):i+1]) for i in range(len(c)+255)]
t = mpf(2)**128/c[2040]; print("trials %.1f; no counter in 2^13: 2^%.1f; 2^16: 2^%.1f; 2^17: 2^%.1f" % (t, *(lg((1-1/t)**2**k) for k in (13, 16, 17))))
n = mpf(2)**136; q = mpf(2)**128
print("self-salting, classical: %.3f q/2^128" % (8*(31*q/n + mpf(2)**297*(q/n)**32/factorial(32))))
q = mpf(2)**63; over = sqrt(mpf(2)**297)*q**32/factorial(32)*(10/n)**16
print("self-salting, quantum: overload norm 2^%.1f; %.2f q^2/2^128" % (lg(over), 8*(sqrt(310/n) + over)**2*2**128))
for k in (2, 3, 13, 14): print(f"a last slot with {k} values: about 2^{lg((factorial(k)*n**(k-1))**(mpf(1)/k)):.1f}")
print("quantum collision: 2^%.1f queries" % (136/3))

# The combinatorial step of Theorem 4, on every history of tiny random chains.
rng = np.random.default_rng(1); clean = forks = 0
for _ in range(20000):
    F = np.where(rng.random((7, 4, 4)) < .8, rng.integers(0, 4, (7, 4, 4)), -1); levels = [[(0, 0)]]
    for j in range(1, 7):
        nxt = [h + (b,) for h in levels[-1] for b in range(4) if F[j, h[-1], b] == h[-2]]
        if not nxt: break
        levels.append(nxt)
    both = any((F[j, h[-2]] == h[-3]).sum() > 1 and (F[j+1, h[-1]] == h[-2]).any() for j in range(1, min(6, len(levels))) for h in levels[j])
    if not both: clean += 1; forks += len(levels[-1]) > 1; assert all(len(l) == 1 for l in levels[:-1])
print(f"histories: {clean} tables with no forked and confirmed pair; {forks} fork, all in the last slot")
