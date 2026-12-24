"""The Ascon VRF with a 136-bit key and a self-binding public key (designs/d-symmetric/proofs.md, section 9), on d-symmetric's slim proof at full size."""
import sys
from math import factorial, log2
sys.dont_write_bytecode = True; sys.path.append((str(__import__("pathlib").Path(__file__).resolve().parents[2]) + "/designs/d-symmetric"))
from lean import H, Lean, R, X, add, attempt, cut, join, lin, parts
def lift(k): return k % 2**128 | (k & k >> 64) % 2**64 << 128 | k >> 128 << 192            # k1, k2, k1 AND k2, k3
def taps(*seed): return [[i for i in range(200) if r >> i & 1] for r in cut(H(160*200, *seed), 200, 160)]
class Hardened:
    n, ybits, params = 136, 320, (840, 9)
    def half(s, k, h): k1, k2, k3 = cut(k, 64, 3); return R.fwd(cut(h ^ join((k1, 0, k3, 0, k2), 64), 1, 320), range(6))
    def key(s, seed, k):
        z, w = R.fwd(s.half(k, H(320, "K", seed)), range(6, 11)), cut(lift(k), 1, 200); p1 = join(add(z[:160], lin(taps("M1", seed), w)), 1)
        return seed, p1, join(add(z[160:], lin(taps("M2", seed, p1), w)), 1)
    def run(s, k, pk, x):
        mid = s.half(k, H(320, "F", pk, x)); y = add(R.fwd(mid, range(6, 12)), lin(R.LAM, cut(k % 2**128 << 192, 1, 320)))
        return join(y, 1), lift(k) | join(s.half(k, H(320, "K", pk[0])), 1) << 200 | join(mid, 1) << 520
    def call(s, w, mid, h, last):
        first, p = [0]*320, cut(h ^ R.RC[0], 1, 320)
        for j in range(64):
            a = R.anf([R.SB[join(p[j::64], 1) ^ (k & 5 | (k & 2) << 3)] for k in range(8)]); assert not any(a[5:])
            first[j::64] = [X(m for m, c in zip([1]+w[j:200:64], a) if c >> i & 1) for i in range(5)]
        return add(R.fwd(lin(R.LAM, first), (1, 2, 3)), R.back(mid, (5, 4))) + add(R.fwd(mid, (6, 7, 8)), R.back(last, (10, 9)))
    def circuit(s, pk, x, y):
        M = taps("M1", pk[0])+taps("M2", *pk[:2])
        return lambda w: ([w[j] & w[64+j] ^ w[128+j] for j in range(64)] + s.call(w, w[200:520], H(320, "K", pk[0]), add(lin(M, w), pk[1] | pk[2] << 160)) +
                          s.call(w, w[520:], H(320, "F", pk, x), add(R.keyed_layer(R.SBI, lin(R.LAMI, cut(y, 1, 320)), 3, w), R.RC[11])))
if __name__ == "__main__":
    print(f"binding error a query: 2^{136*12-160*11-log2(factorial(12)):.1f} + 2^{log2(1024*1023/2)-160:.1f}")
    F = Hardened(); k = H(136, "test key"); pk = F.key(H(128, "seed"), k); y, w = F.run(k, pk, "x")
    for shape in (14, 117, 17), (14, 117, 19), (11, 115, 17), (9, 112, 17), (7, 109, 17), (12, 118, 17), (9, 114, 17): print("computed", shape, sum(parts(840, 9, *shape).values())+40)
    for shape in (9, 112, 17), (12, 118, 17): print("proved and verified", shape, attempt(F, Lean("hardened", 840, 9, *shape), pk, "x", y, w), flush=True)
    holds = lambda pk, y, w: not any(F.circuit(pk, "x", y)(cut(w, 1, 840))); assert holds(pk, y, w)
    print("keys with one bit flipped that satisfy the circuit:", sum(holds(pk, *F.run(k ^ 1 << i, pk, "x")) for i in range(136)), "of 136")
    print("witnesses with one bit flipped:", sum(holds(pk, y, w ^ 1 << i) for i in range(840)), "of 840")
    P = Lean("hardened", 840, 9, 14, 120)
    print("false proofs accepted:", attempt(F, P, pk, "x", y ^ 1, w, "value")[0]+attempt(F, P, pk, "x", *F.run(k ^ 1 << 130, pk, "x"), "key")[0], "of 2")
