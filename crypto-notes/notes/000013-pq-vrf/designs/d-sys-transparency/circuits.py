"""The Boolean circuits that the list proof is run on. Each maps public row bits and secret key bits to outputs that must be 0."""
from functools import reduce
from operator import xor
ROW, KEY, XOR, AND = range(4)
def X(xs): return reduce(xor, xs, 0)
def bits(x, n): return [x >> i & 1 for i in range(n)]
def num(b): return sum(x << i for i, x in enumerate(b))
def add(a, b): return [x ^ y for x, y in zip(a, bits(b, len(a)) if type(b) is int else b)]
def gmul(a, b, p):
    r, top = 0, 1 << p.bit_length()-1
    while b:
        if b & 1: r ^= a
        a <<= 1; b >>= 1
        if a & top: a ^= p
    return r
def linear(f, x):
    "Apply a square F_2-linear map, given on integers, to wires. Sums of four wires are shared."
    n = len(x); cols = [f(1 << i) for i in range(n)]
    return [X(X(x[i] for i in range(g, min(n, g+4)) if cols[i] >> o & 1) for g in range(0, n, 4)) for o in range(n)]

class Wire:
    def __init__(s, C, i): s.C, s.i = C, i
    def __xor__(s, o): return s if o == 0 else s.C.gate(XOR, s, s.C.one if o == 1 else o)
    def __and__(s, o): return s.C.gate(AND, s, o)
    __rxor__ = __xor__
class Circuit:
    "Nodes are (type, operand, operand, AND-depth). The last key bit is the constant 1."
    def __init__(s, rows, keys, f):
        s.nodes = [(ROW, i, 0, 0) for i in range(rows)] + [(KEY, i, 0, 0) for i in range(keys+1)]
        s.rows, s.keys, s.seen = rows, keys, {}
        *w, s.one = [Wire(s, i) for i in range(len(s.nodes))]
        s.out = [x.i for x in f(w[:rows], w[rows:])]; s.depth = max(n[3] for n in s.nodes)
        s.xors, s.ands = [[] for _ in range(s.depth+1)], [[] for _ in range(s.depth+1)]
        for i, (t, a, b, d) in enumerate(s.nodes):
            if t >= XOR: (s.xors if t == XOR else s.ands)[d].append((i, a, b))
    def gate(s, t, a, b):
        n = (t, *sorted((a.i, b.i)), max(s.nodes[a.i][3], s.nodes[b.i][3]) + (t == AND))
        if n not in s.seen: s.seen[n] = Wire(s, len(s.nodes)); s.nodes.append(n)
        return s.seen[n]
    def messages(s, nu): return sum(2*nu + 2*(len(g)-1).bit_length() + 3 for g in s.ands[1:])
def split(x, n): return [x[i:i+n] for i in range(0, len(x), n)]

# ---- Ascon; bit 64 j + b is bit b of lane j ----
P320, ROT = 1 << 320 | 27, ((19, 28), (61, 39), (1, 6), (10, 17), (7, 41))
def E(k, h):
    x = split(h, 64); x[1], x[2] = add(x[1], k), add(x[2], k[64:])
    for r in range(12):
        x[0], x[4], x[2] = add(x[0], x[4]), add(x[4], x[3]), add(add(x[2], x[1]), 0xf0-15*r)
        x = [[b & c ^ c ^ a for a, b, c in zip(x[j], x[(j+1) % 5], x[(j+2) % 5])] for j in range(5)]
        x[1], x[0], x[3], x[2] = add(x[1], x[0]), add(x[0], x[4]), add(x[3], x[2]), add(x[2], 2**64-1)
        if r == 11: x[3], x[4] = add(x[3], k), add(x[4], k[64:])
        x = [[v[i] ^ v[(i+a) % 64] ^ v[(i+b) % 64] for i in range(64)] for v, (a, b) in zip(x, ROT)]
    return sum(x, [])
def by(g, x): return linear(lambda v: gmul(v, g, P320), x)
def ascon_rotation(gamma, delta):
    "Row: odd label, even label. Keys: odd, even."
    return Circuit(640, 256, lambda z, k: add(E(k[128:], add(by(gamma, E(k[:128], z[:320])), delta)), z[320:]))
def anchor(alpha, beta):
    def f(z, k):
        y, t, c, h0, h1, h2 = split(z, 320); r = E(k, h0)[:128]
        return add(E(r, h1), t) + add(E(k, add(by(alpha, add(E(r, h2), c)), beta)), y)
    return Circuit(1920, 128, f)
def carry(g):
    "Keys: the entry's own, and the new one. The row ends with its 160-bit share and a byte of flags."
    def f(z, k):
        label, t, c, e, D, *h, m0, m1, end = split(z, 320); gives, takes, record = end[160:163]; r = E(k[:128], h[0])[:128]
        u, d, p = add(by(g[1], add(E(r, h[2]), c)), g[3]), add(E(r, h[3]), e), E(r, h[4]); when = lambda b, x: [b & w for w in x]
        G = lambda p, d: E([0]*128, add(add(by(g[0], p), u), by(g[2], d)))[:160]
        s = add(when(gives, G(p, add(d, when(record, add(d, D))))), when(takes, G(label, d)))
        return add(E(r, h[1]), t) + add(s, add(add(E(k[128:], m0), E(k[128:], m1)), end[:160]))
    return Circuit(12*320+168, 256, f)

# ---- AES. Inversion runs in a tower of quadratic extensions: 36 ANDs at depth 4 ----
NU = {1: 1, 2: 2, 4: 8}                                     # z^2 = z + NU over a subfield of 1, 2 or 4 bits
def tint(a, b, n): return num(tmul(bits(a, n), bits(b, n)))
def tmul(a, b):
    m = len(a)//2
    if not m: return [a[0] & b[0]]
    lo, hi, mid = tmul(a[:m], b[:m]), tmul(a[m:], b[m:]), tmul(add(a[:m], a[m:]), add(b[:m], b[m:]))
    return add(lo, linear(SCALE[m].__getitem__, hi)) + add(mid, lo)
SCALE, SQUARE = {}, {}
for m in NU: SCALE[m], SQUARE[m] = [tint(v, NU[m], m) for v in range(1 << m)], [tint(v, v, m) for v in range(1 << m)]
def tinv(a):
    m = len(a)//2; s = add(a[:m], a[m:])
    if m == 1: return s + a[m:]
    n = tinv(add(tmul(s, a[m:]), add(linear(SQUARE[m].__getitem__, s), linear(lambda v: SCALE[m][SQUARE[m][v]], a[m:]))))
    return tmul(s, n) + tmul(a[m:], n)
def powers(g): return reduce(lambda p, _: p + [tint(p[-1], g, 8)], range(8), [1])
_p = next(p for p in map(powers, range(2, 256)) if p[8] ^ p[4] ^ p[3] ^ p[1] ^ p[0] == 0)
TOWER = [X(_p[i] for i in range(8) if v >> i & 1) for v in range(256)]
OUT = [gmul(TOWER.index(v), 0x1f, 0x101) for v in range(256)]
def sbox(b): return add(linear(OUT.__getitem__, tinv(linear(TOWER.__getitem__, b))), 0x63)
def xobs(b): return linear(TOWER.index, tinv(linear(OUT.index, add(b, 0x63))))
def times(c, b): return linear(lambda v: gmul(v, c, 0x11b), b)
def mix(b):
    at = lambda i, t: b[i & 12 | (i+t) % 4]
    return [add(add(times(2, add(b[i], at(i, 1))), at(i, 1)), add(at(i, 2), at(i, 3))) for i in range(16)]
def decrypt(rk, s):
    for r in range(10, 0, -1):
        b = split(add(s, rk[r]), 8)
        if r < 10: b = mix([add(b[i], times(4, add(b[i], b[i ^ 2]))) for i in range(16)])
        s = sum((xobs(b[13*i % 16]) for i in range(16)), [])
    return add(s, rk[0])
def aes_rotation(delta):
    "Row: old label, new label. Keys: both lists of round keys. The two decryptions run side by side."
    return Circuit(256, 2816, lambda z, k: add(add(decrypt(split(k[:1408], 128), z[:128]), decrypt(split(k[1408:], 128), z[128:])), delta))

if __name__ == "__main__":
    assert num(E([0]*128, bits(0x0000080100cc0002, 320))) % 2**64 == 0x9b1e5494e934d681 and num(sbox(bits(0x53, 8))) == 0xed   # Ascon-Hash256's initial state, as SP 800-232 lists it; FIPS 197, section 5.1.1
    assert all(num(xobs(sbox(bits(v, 8)))) == v for v in range(256))
    for name, C in dict(ascon=ascon_rotation(3**201, 1), aes=aes_rotation(1), anchor=anchor(3**201, 1), carry=carry([3**200]*4)).items():
        print(name, "nodes", len(C.nodes), "ANDs", sum(map(len, C.ands)), "depth", C.depth, "messages at 2^18 rows", C.messages(18))
