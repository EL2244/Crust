"""The protocols of RFC 9497 in Python's integers, with the points of the NIST curves from PyCryptodome."""
import hashlib
from Crypto.PublicKey import ECC

two = lambda i: i.to_bytes(2, "big")
frame = lambda s: two(len(s)) + s
ERRORS = ["verify", "deserialize", "inputValidation", "invalidInput", "inverse", "deriveKeyPair"]

class Error(Exception):
    pass

def xmd(H, msg, dst, n):
    dst += bytes([len(dst)])
    b0 = H(bytes(H().block_size) + msg + two(n) + b"\0" + dst).digest()
    out, b = b"", bytes(len(b0))
    while len(out) < n:
        b = H(bytes(s ^ t for s, t in zip(b0, b)) + bytes([len(out) // len(b0) + 1]) + dst).digest()
        out += b
    return out[:n]

class Suite:
    order = "little"
    def scalar(G, k): return k.to_bytes(G.Ns, G.order)
    def tag(G, label, mode): return label + b"OPRFV1-" + bytes([mode]) + b"-" + G.name.encode()
    def hs(G, mode, m): return G.to_scalar(G.tag(b"HashToScalar-", mode), m)
    def frames(G, *P): return b"".join(frame(G.element(Q)) for Q in P)
    def derive(G, mode, seed, info):
        for counter in range(256):
            if k := G.to_scalar(G.tag(b"DeriveKeyPair", mode), seed + frame(info) + bytes([counter])):
                return k
        raise Error("deriveKeyPair")
    def composites(G, mode, B, C, D):
        seed = G.hash(G.frames(B) + frame(G.tag(b"Seed-", mode)))
        M = Z = G.mul(0, G.g)
        for i, (c, d) in enumerate(zip(C, D)):
            w = G.hs(mode, frame(seed) + two(i) + G.frames(c, d) + b"Composite")
            M, Z = G.add(G.mul(w, c), M), G.add(G.mul(w, d), Z)
        return M, Z
    def prove(G, mode, k, B, C, D, r):
        M = G.composites(mode, B, C, D)[0]
        c = G.hs(mode, G.frames(B, M, G.mul(k, M), G.mul(r, G.g), G.mul(r, M)) + b"Challenge")
        return c, (r - c * k) % G.n
    def verify(G, mode, B, C, D, c, s):
        M, Z = G.composites(mode, B, C, D)
        t2, t3 = G.add(G.mul(s, G.g), G.mul(c, B)), G.add(G.mul(s, M), G.mul(c, Z))
        if G.hs(mode, G.frames(B, M, Z, t2, t3) + b"Challenge") != c:
            raise Error("verify")
    def input(G, mode, x):
        P = G.to_group(G.tag(b"HashToGroup-", mode), x)
        if G.zero(P):
            raise Error("invalidInput")
        return P
    def output(G, x, info, N): return G.hash(frame(x) + (b"" if info is None else frame(info)) + G.frames(N) + b"Finalize")
    def tweak(G, info): return G.hs(2, b"Info" + frame(info))
    def tweaked(G, k, info):
        if t := (k + G.tweak(info)) % G.n:
            return t
        raise Error("inverse")

class Toy(Suite):
    name, n, g, Ne, Ns, Nh = "toy", 11, 2, 1, 2, 32
    def to_group(G, dst, m): return int.from_bytes(xmd(hashlib.sha256, m, dst, 4), "big") % 11
    def to_scalar(G, dst, m): return G.to_group(dst, m) if m[0] < m[-1] else 0
    def hash(G, m): return hashlib.sha256(m).digest()
    def add(G, P, Q): return (P + Q) % 11
    def mul(G, k, P): return k * P % 11
    def zero(G, P): return P == 0
    def element(G, P): return bytes([P])

class Nist(Suite):
    order = "big"
    def __init__(G, bits, H, L, Z):
        c = ECC._curves[f"p{bits}"]
        G.name, G.curve, G.H, G.L, G.Z = f"P{bits}-SHA{8 * H().digest_size}", f"p{bits}", H, L, Z
        G.p, G.b, G.n, G.g = int(c.p), int(c.b), int(c.order), c.G
        G.Ns, G.Nh = (bits + 7) // 8, H().digest_size
        G.Ne = G.Ns + 1
    def sswu(G, u):
        p, Z = G.p, G.Z
        t = (Z * Z * u**4 + Z * u * u) % p
        x = G.b * pow(3, -1, p) * (1 + pow(t, -1, p)) % p if t else G.b * pow(-3 * Z, -1, p) % p
        for x in (x, Z * u * u * x % p):
            y = pow(x**3 - 3 * x + G.b, (p + 1) // 4, p)
            if (y * y - x**3 + 3 * x - G.b) % p == 0:
                return ECC.EccPoint(x, y if y % 2 == u % 2 else -y % p, G.curve)
    def to_group(G, dst, m):
        u = xmd(G.H, m, dst, 2 * G.L)
        return G.add(*(G.sswu(int.from_bytes(s, "big") % G.p) for s in (u[:G.L], u[G.L:])))
    def to_scalar(G, dst, m): return int.from_bytes(xmd(G.H, m, dst, G.L), "big") % G.n
    def hash(G, m): return G.H(m).digest()
    def add(G, P, Q): return P + Q
    def mul(G, k, P): return P * k
    def zero(G, P): return P.is_point_at_infinity()
    def element(G, P): return b"\0" if G.zero(P) else bytes([2 + int(P.y) % 2]) + int(P.x).to_bytes(G.Ns, "big")

class Scalars(Suite):
    """ristretto255 and decaf448, as far as no operation of the group is needed."""
    def __init__(G, name, n, size, expand):
        G.name, G.n, G.Ne, G.Ns, G.Nh, G.expand = name, n, size, size, 64, expand
    def to_scalar(G, dst, m): return int.from_bytes(G.expand(m, dst), "little") % G.n

toy = Toy()
P256, P384, P521 = Nist(256, hashlib.sha256, 48, -10), Nist(384, hashlib.sha384, 72, -12), Nist(521, hashlib.sha512, 98, -4)
R255 = Scalars("ristretto255-SHA512", 2**252 + 0x14def9dea2f79cd65812631a5cf5d3ed, 32,
               lambda m, dst: xmd(hashlib.sha512, m, dst, 64))
D448 = Scalars("decaf448-SHAKE256", 2**446 - 0x8335dc163bb124b65129c96fde933d8d723a70aadc873d6d54a7bb0d, 56,
               lambda m, dst: hashlib.shake_256(m + two(64) + dst + bytes([len(dst)])).digest(64))
