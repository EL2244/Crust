"""The groups and functions of SPAKE2 and SPAKE2+, from the packages PyCryptodome and cryptography."""
import hashlib, hmac
from Crypto.PublicKey import ECC
from Crypto.Signature import eddsa
from cryptography.hazmat.primitives import cmac, hashes
from cryptography.hazmat.primitives.ciphers import algorithms
from cryptography.hazmat.primitives.kdf.hkdf import HKDF

x = lambda s: "x" + s.hex()
framed = lambda *S: b"".join(len(s).to_bytes(8, "little") + s for s in S)

class Group:
    def __init__(self, name, curve, h, size, oid):
        c = ECC._curves[curve]
        self.name, self.curve, self.h, self.size, self.oid = name, curve, h, size, oid
        self.P, self.p, self.q, self.edwards = c.G, int(c.order), int(c.p), h > 1
        self.I, self.width = c.G.point_at_infinity(), -(-self.p.bit_length() // 8)
        self.M, self.N = (self.decompress(self.generate(f"{oid} point generation seed ({r})".encode())) for r in "MN")

    def encode(self, X):
        a, b = map(int, X.xy)
        if self.edwards:
            return (b | (a & 1) << 8 * self.size - 1).to_bytes(self.size, "little")
        return b"\0" if X == self.I else b"\4" + a.to_bytes(self.size - 1) + b.to_bytes(self.size - 1)

    def decompress(self, s):
        """The point, or None."""
        try:
            X = eddsa.import_public_key(s).pointQ if self.edwards else ECC.import_key(s, curve_name=self.curve).pointQ
        except ValueError:
            return None
        return X if not self.edwards or self.encode(X) == s else None

    def candidate(self, seed, i):
        blocks = [hashlib.sha256(seed).digest()]
        while len(blocks) < i + 3:
            blocks.append(hashlib.sha256(blocks[-1]).digest())
        s = bytearray(b"".join(blocks[i:])[:self.size])
        if self.name == "edwards448":
            s[-1] &= 0x80
        elif not self.edwards:
            s[0] = 2 | s[0] & 1
        return bytes(s)

    def suitable(self, s):
        X = self.decompress(s)
        return X is not None and X != self.I and X * self.p == self.I

    def generate(self, seed):
        return next(s for i in range(5000) if self.suitable(s := self.candidate(seed, i)))

    def small(self, rng):
        """A point of small order other than the unit, on a curve that has one."""
        while (X := self.decompress(self.candidate(rng.randbytes(8), 0))) is None or X * self.p == self.I:
            pass
        return X * self.p

GROUPS = [Group("P256", "p256", 1, 33, "1.2.840.10045.3.1.7"), Group("P384", "p384", 1, 49, "1.3.132.0.34"),
          Group("P521", "p521", 1, 67, "1.3.132.0.35"), Group("edwards25519", "ed25519", 8, 32, "edwards25519"),
          Group("edwards448", "ed448", 4, 57, "edwards448")]
HASHES = {"SHA256": hashes.SHA256, "SHA512": hashes.SHA512}
digest = lambda f, data: hashlib.new(f, data).digest()
kdf = lambda f, ikm, info, L, salt=None: HKDF(HASHES[f](), L, salt, info).derive(ikm)

def mac(f, m, key, message):
    if m == "HMAC":
        return hmac.digest(key, message, f)
    c = cmac.CMAC(algorithms.AES(key))
    c.update(message)
    return c.finalize()

def malformed(g, X):
    """Strings near the encoding of X that represent no element."""
    s = g.encode(X)
    yield from (b"", s[:-1], s + b"\0")
    if g.edwards:
        yield g.q.to_bytes(g.size, "little")
        yield (1 | 1 << 8 * g.size - 1).to_bytes(g.size, "little")
    else:
        yield from (s[:-1] + bytes([s[-1] ^ 1]), b"\5" + s[1:], bytes([2 + s[-1] % 2]) + s[1:g.size])
