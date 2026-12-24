"A second implementation of the 136-bit Ascon VRF's public key and value, and flipped bits of the value in its circuit."
import random, sys; sys.dont_write_bytecode = True; sys.path.append((str(__import__("pathlib").Path(__file__).resolve().parents[2]) + "/designs/d-symmetric"))
import lean
from lean import H, R, cut, join, lin
def permute(x):
    "Ascon-p[12] without its last linear layer."
    a, b, c, d, e = cut(x, 64, 5)
    for r in range(12):
        if r: a, b, c, d, e = [(v ^ (u := v | v << 64) >> i ^ u >> j) % 2**64 for v, i, j in ((a, 19, 28), (b, 61, 39), (c, 1, 6), (d, 10, 17), (e, 7, 41))]
        c ^= 0xf0 - 15*r ^ b; a ^= e; e ^= d
        a, b, c, d, e = a ^ ~b & c, b ^ ~c & d, c ^ ~d & e, d ^ ~e & a, e ^ ~a & b
        b ^= a; a ^= e; d ^= c; c ^= 2**64-1
    return join((a, b, c, d, e), 64)
F = lean.SelfBindingAscon(); random.seed(2); same = 0
for _ in range(20):
    k = random.getrandbits(136); a, b, c = cut(k, 64, 3); pk = F.key(random.getrandbits(128), k); P = lambda h: permute(h ^ join((a, 0, c, 0, b), 64))
    z = join(R.layer(R.SBI, cut(P(H(320, "K", pk[0])), 1, 320)), 1) ^ R.RC[11]; w = join((a, b, a & b, c), 64)
    M = lambda *s: join([bin(r & w).count("1") & 1 for r in cut(H(32000, *s), 200, 160)], 1); p1 = z % 2**160 ^ M("M1", pk[0])
    same += pk[1:] == (p1, z >> 160 ^ M("M2", pk[0], p1)) and F.run(k, pk, "x")[0] == join(lin(R.LAM, cut(P(H(320, "F", pk, "x")) ^ join((0, 0, 0, a, b), 64), 1, 320)), 1)
print("keys and values equal to the README's formulas:", same, "of 20"); assert same == 20
y, w = F.run(k, pk, "x"); ok = lambda pk, y: not any(F.circuit(pk, "x", y)(cut(w, 1, 840))); assert ok(pk, y)
bad = sum(ok(pk, y ^ 1 << i) for i in range(320)); print("values with one bit flipped that pass:", bad, "of 320"); assert not bad
