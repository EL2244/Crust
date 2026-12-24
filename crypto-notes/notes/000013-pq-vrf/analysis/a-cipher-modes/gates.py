"""Two-input gates for each key in searches of our Ascon and AES modes. Memory access and copying are free.
The interpolated search also computes backwards from all 320 output bits, which our mode shows and Ascon's standard modes do not.
A polynomial has column degree d if each monomial involves at most d of the 64 columns. Listing its values takes d XORs each (keysearch.c)."""
from itertools import combinations
from math import comb, log2
ROT = ((0, 19, 28), (0, 61, 39), (0, 1, 6), (0, 10, 17), (0, 7, 41)); FACTORS = ((2, 21), (6, 10), (8, 16), (1, 24), (2, 17))
ROUND, SBOXI = 64*16+640, 22; FULL = 12*ROUND
def rank(vs):
    b = []
    for v in vs:
        for x in b: v = min(v, v ^ x)
        if v: b.append(v)
    return len(b)
def monomials(d): return sum(comb(64, i)*3**i for i in range(d+1))
def cost(bits, share):
    "Match these (lane, column) bits at the input of round 8. The forward half serves 'share' keys."
    need = {}
    for i, j in bits:
        for r in ROT[i]: need.setdefault((j+r) % 64, []).extend(FACTORS[i])
    f = sum(map(rank, need.values()))+len(bits); cols = len({j for _, j in bits}); extra = sum(4*(len(v)-rank(v)) for v in need.values())
    setup = (f*64+FULL)*monomials(32)/2**128
    return (32*f+6*len(bits)+extra+setup)/share + cols*(5*27+SBOXI) + 2*len(bits) + FULL/2**len(bits), f, 5*cols, len(bits)
def show(name, g, note=""): print(f"{name:62} {g:7.0f} gates a key, 2^{128+log2(g):.1f} in all  {note}")
show("AES-128 key search (2023/940, median 2^141.89)", 2**14.89); show("Ascon, plain search", FULL)
first = [(i, 0) for i in range(5)]
show("interpolated, one value, one S-box (as run)", cost(first, 1)[0], cost(first, 1)[1:])
show("the same, two inputs equal in the unkeyed lanes", cost(first, 2)[0])
for share in 1, 2:
    best = min(cost(s, share) for j in range(1, 33) for n in range(4, 11) for s in combinations(first+[(i, j) for i in range(5)], n))
    show(f"interpolated, two S-boxes, {share} keys for each forward half", best[0], best[1:])
print(f"  memory 2^{log2(best[1]*monomials(32)):.1f} bits")
low = sum(comb(32, i) for i in range(10))
show("small memory: 3 rounds interpolated on each side, 32 variables", (4*320+4*ROUND+11*16+10)/2+5*9+SBOXI+10+FULL/32+FULL*low/2**32, f"{2*5*low/8e6:.0f} MB of coefficients")
print("With more key bits on the input side only (estimated):")
show("  8 more bits, interpolated", 2**8*32*30/2)
for xors in 640, 1600: show(f"  backwards only, inverse linear layer of {xors} XORs", 9*320+7*64*SBOXI+6*xors)
for users in 20, 30: show(f"  d-ring forwards, 2^{users} keys, four inputs equal when unkeyed", 2**(32-users)*(8*320+7*ROUND)/4)
print("Fixed-key AES-128 with feed-forward, one byte varied and one matched (estimated):"); show("  67 S-boxes", 67*113+17*92)
show("  106 S-boxes forwards, against two nodes with one cipher key", (106*113+26*92)/2); show("AES-128 by bicliques, 2^126.1 calls (2011/449)", 2**(14.89-1.9))
print("Linearisation in the key from known values, with Strassen's exponent:")
for f, b in (3, 2), (4, 2), (4, 3), (5, 3), (6, 4):
    m = log2(monomials(max(2**(f-1), 3**(b-1)))); print(f"  {f+b:2} rounds: 2^{m:.1f} unknowns, 2^{m-log2(320):.1f} values, 2^{2.807*m:.0f} gates (2^{2*m:.0f} at exponent 2)")
print("Hashed inputs, 2^128 hashes:")
for a in 2, 6, 7: print(f"  expected pairs that differ in {a} columns: 2^{255-320+log2(comb(64, a)*31**a):.1f}")
for d in 2, 3: print(f"  expected affine cubes of dimension {d}: at most 2^{128*2**d-320*(2**d-d-1)}")
