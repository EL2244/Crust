"""Tests of ref.py: the function against a separate Ascon, faults in the wires, and the order of the host's messages."""
import os; ROOT = os.path.dirname(os.path.abspath(__file__))+"/../.."
import sys, random
sys.dont_write_bytecode = True; sys.path.insert(0, ROOT+"/designs/d-ring")
import numpy as np, ref, calc
from ref import *
random.seed(1); MASK = 2**64-1
SB = [4,11,31,20,26,21,9,2,27,5,8,18,29,3,6,28,30,19,7,14,0,13,17,24,16,12,1,25,22,10,15,23]
rot = lambda x, r: (x >> r | x << 64-r) & MASK
Lam = lambda s: [x ^ rot(x, a) ^ rot(x, b) for x, (a, b) in zip(s, ((19, 28), (61, 39), (1, 6), (10, 17), (7, 41)))]
def P(s):
    for r in range(12):
        s[2] ^= (15-r) << 4 | r; col = [SB[sum((s[i] >> j & 1) << 4-i for i in range(5))] for j in range(64)]
        s = Lam([sum((c >> 4-i & 1) << j for j, c in enumerate(col)) for i in range(5)])
    return s
def mine(k, h): k1, k2, k3 = cut(k, 64, 3); return join(P(cut(h ^ join([k1, 0, k3, 0, k2], 64), 64, 5)), 64) ^ join(Lam([0, 0, 0, k1, k2]), 64)
print("F as the README states it:", same := all(Ascon().run(k, "x") == (mine(k, H(320, "key")), mine(k, H(320, "input", "x"))) for k in [random.getrandbits(160) for _ in range(10)]))

class Faulty(Wires):
    "Flips one wire, computes the later ones from it, and notes where that wire's own constraint is listed."
    def __init__(s, which): super().__init__(); s.which, s.count = which, 0
    def take(s, n, make):
        w = make().copy()
        if s.count == s.which: w[random.randrange(n), 0] ^= np.uint64(1); s.own = len(s.zero)
        s.count += 1; return w
caught = tried = 0
F = Ascon(); k = random.getrandbits(F.n); v = F.run(k, "x")[1]; W = Faulty(-1); F.circuit(W, "x", v, k); assert not cat(W.zero).any()
for which in range(1, W.count):
    for _ in range(25): V = Faulty(which); F.circuit(V, "x", v, k); tried += 1; caught += bool(V.zero[V.own].any())
print("propagated faults caught by the faulty wire's own constraint:", caught, "of", tried); assert same and caught == tried

S = Proof(calc.table(10))
def intercepts(ring, x):
    _, _, rows, res = S.expand(H(256, 0, S.id, (ring, x, "m", 0), 7), {2: 2, 3: 3}); return ints(S.tags(rows, res, [0]*312)[1184:1195])
u = intercepts(1, "x")
print("same coins; selector intercepts that survive a change of ring hash, and of input:", *(sum(a == b for a, b in zip(u, intercepts(*o))) for o in ((2, "x"), (1, "y"))), "of 11")
