#!/usr/bin/env python3
"""The hybrid VRF of README.md, on the Python references of the three post-quantum VRFs. It is slow and not constant-time.
usage: combiner.py [aes-sum] [ascon] [lattice]"""
import hashlib, importlib.util, itertools, secrets, sys
from pathlib import Path
sys.dont_write_bytecode = True

def H(size, tag, *parts):
    fields = (b"HybridVRF-P521", tag.encode(), *parts)
    return hashlib.shake_256(b"".join(len(f).to_bytes(8, "big") + f for f in fields)).digest(size)
def number(s): return int.from_bytes(s, "big")

# ---- P-521. Points are affine, and None is the identity. ----
Q = 2**521 - 1
ORDER = 2**521 - 0x5AE79787C40D069948033FEB708F65A2FC44A36477663B851449048E16EC79BF7
B = 0x51953EB9618E1C9A1F929A21A0B68540EEA2DA725B99B315F3B8B489918EF109E156193951EC7E937B1652C0BD3BB1BF073573DF883D2C34F1EF451FD46B503F00
GX = 0xC6858E06B70404E9CD9E3ECB662395B4429C648139053FB521F828AF606B4D3DBAA14B5E77EFE75928FE1DC127A2FFA8DE3348B3C1856A429BF97E7E31C2E5BD66
def add(P, R):
    if not (P and R): return P or R
    if P[0] == R[0] and P != R: return None
    t = ((3 * P[0]**2 - 3) * pow(2 * P[1], -1, Q) if P == R else (R[1] - P[1]) * pow(R[0] - P[0], -1, Q)) % Q
    x = (t * t - P[0] - R[0]) % Q
    return x, (t * (P[0] - x) - P[1]) % Q
def mul(n, P):
    R = None
    for bit in bin(n % ORDER)[2:]: R = add(add(R, R), P if bit == "1" else None)
    return R
def encode(P): return (2 * P[0] + P[1] % 2 if P else 2 * Q).to_bytes(66, "big")
def decode(n):
    "The point with this encoding, or None. The identity is refused."
    x = n >> 1; square = (x**3 - 3 * x + B) % Q; y = pow(square, (Q + 1) // 4, Q)
    return (x, y if y % 2 == n % 2 else Q - y) if x < Q and y * y % Q == square else None
G = decode(2 * GX)

# ---- ECVRF. A proof packs Gamma, c and z into 522 + 128 + 521 bits. ----
EC_BYTES = 147
def to_curve(m): return next(P for i in itertools.count() if (P := decode(number(H(66, "curve", m, i.to_bytes(4, "big"))) >> 6)))
def challenge(m, *points): return number(H(16, "challenge", m, *map(encode, points)))
def ec_prove(s, m, lie=0):
    P, r = to_curve(m), secrets.randbelow(ORDER); Gamma = mul(s + lie, P)
    c = challenge(m, mul(s, G), P, Gamma, mul(r, G), mul(r, P))
    return (number(encode(Gamma)) << 649 | c << 521 | (r + c * s) % ORDER).to_bytes(EC_BYTES, "big")
def ec_verify(Y, m, proof):
    n = number(proof); Gamma, c, z = decode(n >> 649), (n >> 521) % 2**128, n % 2**521
    if len(proof) != EC_BYTES or not Y or not Gamma or z >= ORDER: return None
    P = to_curve(m)
    return Gamma if c == challenge(m, Y, P, Gamma, add(mul(z, G), mul(-c, Y)), add(mul(z, P), mul(-c, Gamma))) else None

# ---- The hybrid. In keys and proofs the curve's part comes first. ----
class Hybrid:
    def __init__(self, inner): self.inner = inner
    def message(self, pk, x): return H(64, "key", self.inner.name.encode(), pk) + x
    def keygen(self):
        k, inner_pk = self.inner.keygen(); s = 1 + secrets.randbelow(ORDER - 1); pk = encode(mul(s, G)) + inner_pk
        return (k, s, pk), pk
    def evaluate(self, sk, x):
        k, s, pk = sk; m = self.message(pk, x)
        return H(32, "output", m, self.inner.evaluate(k, m), encode(mul(s, to_curve(m))))
    def prove(self, sk, x):
        k, s, pk = sk; m = self.message(pk, x)
        return ec_prove(s, m) + self.inner.prove(k, m)
    def verify(self, pk, x, proof):
        "The output, or None."
        m = self.message(pk, x)
        if not (Gamma := ec_verify(decode(number(pk[:66])), m, proof[:EC_BYTES])): return None
        if not (y := self.inner.verify(pk[66:], m, proof[EC_BYTES:])): return None
        return H(32, "output", m, y, encode(Gamma))

# ---- The post-quantum VRFs, behind one interface. ----
def load(path):
    spec = importlib.util.spec_from_file_location("inner", Path(__file__).resolve().parent.parent / path)
    module = importlib.util.module_from_spec(spec); spec.loader.exec_module(module)
    return module
class Lattice:
    name = "lattice"
    def __init__(self):
        self.vrf = v = load("d-lattice/ref.py").VRF(); self.evaluate, self.prove, self.verify = v.evaluate, v.prove, v.verify
    def keygen(self): return self.vrf.keygen(secrets.token_bytes(32))
class Cipher:
    def __init__(self, name, trees, challenge_bits, widths):
        lean = load("d-symmetric/lean.py"); self.name, self.widths, self.F = name, widths, lean.FUNCTIONS[name]()
        self.system = lean.Lean(name, *self.F.params[:2], trees, challenge_bits); self.value_bytes = self.F.ybits // 8
    def parse(self, pk): return tuple(number(pk[end - w:end]) for w, end in zip(self.widths, itertools.accumulate(self.widths)))
    def output(self, pk, m, value): return H(32, "inner output", pk, m, value.to_bytes(self.value_bytes, "big"))
    def keygen(self):
        k = secrets.randbits(self.F.n)
        pk = b"".join(a.to_bytes(w, "big") for a, w in zip(self.F.key(secrets.randbits(128), k), self.widths))
        return (k, pk), pk
    def evaluate(self, sk, m): k, pk = sk; return self.output(pk, m, self.F.run(k, self.parse(pk), m)[0])
    def prove(self, sk, m):
        k, pk = sk; value, witness = self.F.run(k, self.parse(pk), m); statement = self.parse(pk), m, value
        return value.to_bytes(self.value_bytes, "big") + self.system.prove(statement, self.F.circuit(*statement), witness)
    def verify(self, pk, m, proof):
        if len(pk) != sum(self.widths): return None
        value = number(proof[:self.value_bytes]); statement = self.parse(pk), m, value
        return self.output(pk, m, value) if self.system.verify(statement, self.F.circuit(*statement), proof[self.value_bytes:]) else None
INNER = {"aes-sum": lambda: Cipher("aes-sum", 9, 115, (16, 16, 16)), "ascon": lambda: Cipher("ascon-self-binding", 9, 112, (16, 20, 20)), "lattice": Lattice}

# ---- Tests. ----
def test(name):
    from cryptography.hazmat.primitives.asymmetric import ec
    vrf = Hybrid(INNER[name]()); sk, pk = vrf.keygen(); s = sk[1]
    point = ec.derive_private_key(s, ec.SECP521R1()).public_key().public_numbers()
    assert mul(s, G) == (point.x, point.y) and add(mul(-1, G), G) is None
    inputs = b"first", b"second", b""; proofs = [vrf.prove(sk, x) for x in inputs]
    assert all(vrf.verify(pk, x, proof) == vrf.evaluate(sk, x) for x, proof in zip(inputs, proofs))
    x, proof, other = inputs[0], proofs[0], proofs[1]; m, head, tail = vrf.message(pk, x), proof[:EC_BYTES], proof[EC_BYTES:]
    assert vrf.verify(pk, x, ec_prove(s, m) + tail) == vrf.evaluate(sk, x)      # a fresh nonce leaves the output as it was
    def flip(data, i, mask=1): return data[:i] + bytes([data[i] ^ mask]) + data[i + 1:]
    swapped = encode(mul(s + 1, G)) + pk[66:]
    cheats = [(pk, other), (pk, head + other[EC_BYTES:]), (pk, other[:EC_BYTES] + tail),      # halves from another input
              (pk, head), (pk, tail),                                                       # one half alone
              (pk, ec_prove(s, m, lie=1) + tail), (pk, ec_prove(s + 1, m) + tail),           # a false Gamma
              (pk, flip(proof, 0, 128)), (pk, flip(proof, 100)), (pk, flip(proof, EC_BYTES)),
              (swapped, ec_prove(s + 1, vrf.message(swapped, x)) + tail)]                    # the inner proof under another curve key
    assert not any(vrf.verify(key, x, cheat) for key, cheat in cheats)
    assert not ec_verify(decode(number(encode(None))), m, ec_prove(0, m))
    print(f"{name}: key {len(pk)} B; proofs of {[len(p) for p in proofs]} B accepted with the right outputs; {len(cheats)} of {len(cheats)} cheats refused", flush=True)
if __name__ == "__main__":
    for name in sys.argv[1:] or INNER: test(name)
