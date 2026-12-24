"""Counts for our Ascon mode, which shows its whole output, and for our AES trees.
Gates are two-input gates with free memory, on the terms of analysis/a-cipher-modes/gates.py."""
import random
from math import comb, lgamma, log, log2
lf = lambda n: lgamma(n+1)/log(2)
ROT = ((0, 19, 28), (0, 61, 39), (0, 1, 6), (0, 10, 17), (0, 7, 41)); FACTORS = ((2, 21), (6, 10), (8, 16), (1, 24), (2, 17)); ONES = 2**64-1
def rank(vs):
    b = {}
    for v in vs:
        while v and v.bit_length() in b: v ^= b[v.bit_length()]
        if v: b[v.bit_length()] = v
    return len(b)
def states(x, rounds):
    for r in range(rounds):
        a, b, c, d, f = x; c ^= 0xf0-15*r ^ b; a ^= f; f ^= d
        a, b, c, d, f = a ^ ~b & c, b ^ ~c & d, c ^ ~d & f, d ^ ~f & a, f ^ ~a & b
        x = [(v ^ (u := v | v << 64) >> i ^ u >> j) & ONES for v, (_, i, j) in zip((a ^ f, b ^ a, c ^ ONES, d ^ c, f), ROT)]
        yield sum(v << 64*i for i, v in enumerate(x))
print("1. Linear forms of the state that ignore k3, after rounds 1 to 5"); random.seed(1); rnd = lambda: random.getrandbits(64)
for name, l1, l3 in [("a random input", rnd(), rnd())]+[(f"lanes 1 and 3 all {a} and {b}", a*ONES, b*ONES) for a in (0, 1) for b in (0, 1)]:
    l2 = rnd(); diffs = [[p ^ q for p, q in zip(*(states((k1, l1, l2 ^ rnd() % 256, l3, k2), 5) for _ in "12"))] for k1, k2 in ((rnd(), rnd()) for _ in range(3000))]
    print("  ", name, [320-rank(d) for d in zip(*diffs)])
print("2. Search over (k1, k2), meeting after round r on 13 bits; two inputs share the forward half")
for r in range(2, 7):
    back = 9*320+(8-r)*64*22+(7-r)*640+15*33+3*22; fwd = 256*13*2**(r-1)/2*(r > 3)
    print(f"   r = {r}: 2^{128+log2(back+fwd):.1f}, or 2^{128+log2(back):.1f} if the forward half were free")
print("3. Many keys at common inputs: interpolate both halves, and match c S-boxes of round 8")
def polys(cols):
    need = {}
    for j in cols:
        for i in range(5):
            for r in ROT[i]: need.setdefault((j+r) % 64, set()).update(FACTORS[i])
    return sum(map(rank, need.values()))+5*len(cols)
best, beam = {}, [frozenset([0])]
for c in range(2, 12): beam = sorted({s | {j} for s in beam for j in range(64) if j not in s}, key=polys)[:30]; best[c] = polys(beam[0])
def many(extra, users, unkeyed):
    hashes = lambda t: 2**((unkeyed*(t-1)+lf(t))/t-128)*24*6400
    return min((round(128+log2((32*f+30*c)*2.**(extra-users)/t+167*c+2.**(extra-5*c)*19968+hashes(t)), 1), c, f, t) for c, f in best.items() for t in range(1, 30))
for name, a in ("136 bits, one key", (8, 0, 184)), ("d-ring, 2^20", (32, 20, 160)), ("d-ring, 2^28", (32, 28, 160)), ("d-ring, 2^30", (32, 30, 160)), ("d-ring, 2^32", (32, 32, 160)):
    print("  ", name, "(log2 gates, S-boxes, polynomials, inputs that share)", many(*a))
print(f"4. Theorem A: 2^{12*136-11*160-lf(12):.1f} + 2^{log2(comb(1024, 2))-160:.1f}")
for tau, b, com in (9, 112, 17), (7, 109, 17), (14, 117, 17), (14, 117, 19):
    gap = 8*com-128; M = next(m for m in range(99) if 128-gap*m-lf(m+1) < -145); good, worst = [], []
    for n in (b//tau+(i < b % tau) for i in range(tau)):
        l = min(n-1, 9); x = next(x for x in range(999) if 129+n+x*(l-gap)-lf(x) < -73); good.append(n-l+log2(2**l+2*x+2*M)); worst.append(n+log2(6*M)-good[-1])
    print(f"   Theorem B at {tau, b, com}: B = {sum(good)+max(worst):.1f} of 128.8")
