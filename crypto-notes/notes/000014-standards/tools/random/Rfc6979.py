#!/usr/bin/env python3
"""Rfc6979.py SEED COUNT [ecdsa]: signatures from PyCryptodome and the package cryptography, conversions from Python's
integers, the steps of 3.2 written out below, also for hash functions with short limits, and, if the package ecdsa is
installed, small groups in which r or s can be zero and the variants of 3.6. The last argument asks for these alone."""
import contextlib, hashlib, random, sys
from Crypto.Hash import SHA1, SHA224, SHA256, SHA384, SHA512, SHA3_256
from Crypto.PublicKey import DSA
from Crypto.Signature import DSS
from Crypto.Util.number import isPrime
from cryptography.hazmat.primitives import hashes
from cryptography.hazmat.primitives.asymmetric import ec, utils
try:
    import ecdsa
except ImportError:
    ecdsa = None
rng = random.Random(int(sys.argv[1]))  # the Mersenne Twister
x = lambda s: "x" + s.hex()
HASHES = {"SHA-1": (SHA1, hashes.SHA1, hashlib.sha1), "SHA-224": (SHA224, hashes.SHA224, hashlib.sha224),
          "SHA-256": (SHA256, hashes.SHA256, hashlib.sha256), "SHA-384": (SHA384, hashes.SHA384, hashlib.sha384),
          "SHA-512": (SHA512, hashes.SHA512, hashlib.sha512), "SHA3-256": (SHA3_256, hashes.SHA3_256, hashlib.sha3_256)}
bits2int = lambda q, b: int.from_bytes(b, "big") >> max(0, 8 * len(b) - q.bit_length())
octets = lambda q, v: v.to_bytes((q.bit_length() + 7) // 8, "big")

def prime(bits, f=lambda n: n):
    return next(n for n in iter(lambda: rng.getrandbits(bits) | 1 << bits - 1, None) if isPrime(f(n)))

def dsa(qbits, extra):
    q = prime(qbits)
    c = 2 * prime(extra, lambda n: 2 * n * q + 1)
    return c * q + 1, q, next(g for h in range(2, 99) if (g := pow(h, c, c * q + 1)) != 1)

def conversions():
    q = rng.choice([rng.getrandbits(rng.randrange(1, 40)) + 1, 2**rng.randrange(20), 2**rng.randrange(1, 20) - 1])
    n, v = q.bit_length(), rng.choice([0, q - 1, rng.randrange(q)])
    print(f"qlen {q} => {n} {(n + 7) // 8 * 8}\nqlen 0 => 0 0\nint2octets {q} {v} => {x(octets(q, v))}")
    v = rng.choice([q, q + rng.getrandbits(50)])
    print(f"int2octets {q} {v} => fail")
    for b in (rng.randbytes(rng.randrange(8)), (q << -n % 8).to_bytes((n + 7) // 8, "big")):
        z = bits2int(q, b)
        print(f"bits2int {q} {x(b)} => {z}\nbits2octets {q} {x(b)} => {x(octets(q, z % q))}")
    b = "".join(rng.choices("01", k=max(0, n + rng.randrange(-3, 4))))
    z = int("0" + b[:n], 2)
    print(f"bits2int {q} b{b} => {z}\nbits2octets {q} b{b} => {x(octets(q, z % q))}")

def signatures():
    name = rng.choice(list(HASHES))
    H, m = HASHES[name], rng.randbytes(rng.randrange(200))
    nonce = lambda q, d, r, s: (bits2int(q, H[2](m).digest()) + d * r) * pow(s, -1, q) % q
    p, q, g = dsa(8 * rng.randrange(5, 70), 40)
    d = rng.randrange(1, q)
    key = DSA.construct((pow(g, d, p), g, p, q, d), consistency_check=False)
    sig = DSS.new(key, "deterministic-rfc6979").sign(H[0].new(m))
    r, s = int.from_bytes(sig[:len(sig) // 2], "big"), int.from_bytes(sig[len(sig) // 2:], "big")
    print(f"public-DSA {p} {q} {g} {d} => {key.y}\nsign-DSA-{name} {p} {q} {g} {d} {x(m)} => {nonce(q, d, r, s)} {r} {s}")
    print(f"plain-DSA-{name} {p} {q} {g} {d} {x(m)} {nonce(q, d, r, s)} => {r} {s}")
    print(f"k-drbg-{name} {2**48} {q} {d} {x(H[2](m).digest())} => {nonce(q, d, r, s)}")
    curve = rng.choice([ec.SECP192R1, ec.SECP224R1, ec.SECP256R1])()
    d = rng.randrange(1, q := curve.group_order)
    key = ec.derive_private_key(d, curve)
    r, s = utils.decode_dss_signature(key.sign(m, ec.ECDSA(H[1](), deterministic_signing=True)))
    print(f"sign-P-{curve.key_size}-{name} {d} {x(m)} => {nonce(q, d, r, s)} {r} {s}")

def steps(short):
    """With SHA-1, or with a short hash. Then each line is followed by the same with a limit one byte too low."""
    B, L, calls = (rng.randrange(3, 6), rng.randrange(1, 4), {}) if short else (64, 20, {})
    H = lambda m: calls.setdefault(m, hashlib.sha1(m).digest()[:L])
    pad = lambda K, c: bytes(b ^ c for b in K.ljust(B, b"\0"))
    mac = lambda K, V: H(pad(K, 0x5c) + H(pad(K, 0x36) + V))
    def line(op, longest, args, *result):
        if not short:
            return print(f"{op}-SHA-1", *args, "=>", *result)
        pairs = " ".join(f"{x(a)} {x(b)}" for a, b in calls.items())
        print(f"{op}-table {B} {L} {longest + 1} {len(args)}", *args, pairs, "=>", *result)
        if longest > B + L:
            print(f"{op}-table {B} {L} {longest} {len(args)}", *args, "=> fail")
        calls.clear()
    def seed(X):
        V = mac(K := mac(bytes(L), b"\1" * L + b"\0" + X), b"\1" * L)
        return (K := mac(K, V + b"\1" + X)), mac(K, V)
    def fill(n, K, V, T=b""):
        while 8 * len(T) < n:
            T += (V := mac(K, V))
        return V, T
    def search(q, bad, K, V):
        for _ in range(50):
            V, T = fill(q.bit_length(), K, V)
            if 0 < (k := bits2int(q, T)) < q and k not in bad:
                return k
            V = mac(K := mac(K, V + b"\0"), V)
        raise TimeoutError  # With so short a hash the loop need not end.
    q = rng.choice([3, 4, 5, 129, 255, 256, 257, rng.getrandbits(rng.randrange(2, 50)) + 3])
    n, d, o = rng.randrange(60), rng.randrange(1, q), len(octets(q, 0))
    K, V, X, h, y = rng.randbytes(L), rng.randbytes(L), *(rng.randbytes(rng.randrange(6)) for _ in range(3))
    bh, b = octets(q, bits2int(q, h) % q), "b" + "".join(f"{c:08b}" for c in h)
    line("seed", B + L + 1 + len(X), [x(X)], *map(x, seed(X)))
    W, T = fill(n, K, V)
    line("fill", B + L, [n, x(K), x(V)], x(W), x(T))
    for op, start, size, args in (("search", lambda: (K, V), 0, [x(K), x(V)]), ("generate", X, len(X), [x(X)]),
                                  ("k", octets(q, d) + bh, 2 * o, [d, b]), ("k-whole", octets(q, d) + h, o + len(h), [d, x(h)]),
                                  ("k-additional", octets(q, d) + bh + y, 2 * o + len(y), [d, x(h), x(y)]),
                                  ("k-secret", y + bh, o + len(y), [x(y), x(h)])):
        state = start() if op == "search" else seed(start)
        bad = [search(q, [], *state)][:rng.randrange(2)]
        line(op, B + L + 1 + size, [q, len(bad), *bad, *args], search(q, bad, *state))
    p, q, g = dsa(8, 8)
    d = rng.randrange(1, q)
    r = lambda k: pow(g, k, p) % q
    for m in (rng.randbytes(rng.randrange(4)), rng.randbytes(B + L + 4)):
        s = lambda k: (bits2int(q, H(m)) + d * r(k)) * pow(k, -1, q) % q
        bad = [k for k in range(1, q) if r(k) * s(k) == 0]
        k = search(q, bad, *seed(octets(q, d) + octets(q, bits2int(q, H(m)) % q)))
        line("sign-DSA", max(len(m), B + L + 3), [p, q, g, d, x(m)], k, r(k), s(k))
        k, *others = rng.sample([k for k in range(1, q) if k not in bad], 3)
        H(m)
        line("plain-DSA", max(len(m), B + L), [p, q, g, d, x(m), *bad, k, *others], r(k), s(k))

def small():
    from ecdsa.ellipticcurve import CurveFp, INFINITY, Point, PointJacobi
    from ecdsa.rfc6979 import generate_k
    name = rng.choice(list(HASHES))
    H = HASHES[name][2]
    while True:
        p = prime(rng.randrange(4, 8))
        a, b = rng.randrange(p), rng.randrange(p)
        points = [(u, v) for u in range(p) for v in range(p) if (u**3 + a * u + b - v * v) % p == 0]
        q = len(points) + 1
        if (4 * a**3 + 27 * b * b) % p and q > 6 and isPrime(q):
            break
    E, G = CurveFp(p, a, b, 1), rng.choice(points)
    curve = ecdsa.curves.Curve("small", E, PointJacobi(E, *G, 1, q, generator=True), (1, 2))
    for _ in range(q // 2):
        d, m = rng.randrange(1, q), rng.randbytes(3)
        key = ecdsa.SigningKey.from_secret_exponent(d, curve, H)
        r, s = key.sign_deterministic(m, sigencode=lambda r, s, _: (r, s))
        k = (bits2int(q, H(m).digest()) + d * r) * pow(s, -1, q) % q
        if k != generate_k(q, d, H, H(m).digest()) or rng.random() < 0.1:
            print(f"sign-prime-{name} {p} {a} {b} {G[0]} {G[1]} {q} {d} {x(m)} => {k} {r} {s}")
    U = key.verifying_key.pubkey.point
    print(f"public-prime {p} {a} {b} {G[0]} {G[1]} {q} {d} => {U.x()} {U.y()}")
    q = prime(8 * rng.randrange(1, 70))
    d, h, y = rng.randrange(1, q), octets(q, rng.randrange(q)), rng.randbytes(rng.randrange(40))
    bad = [generate_k(q, d, H, h, i, y) for i in range(rng.randrange(3))]
    if (k := generate_k(q, d, H, h, len(bad), y)) not in bad:
        print(f"k-additional-{name} {q} {len(bad)}", *bad, d, x(h), x(y), "=>", k)
        print(f"k-whole-{name} {q} {len(bad)}", *bad, d, x(h + y), "=>", k)
    print(f"k-secret-{name} {q} 0 {x(octets(q, d))} {x(h + y)} => {generate_k(q, d, H, h + y)}")
    q = rng.choice([3, 5, 251])
    ks = [generate_k(q, 1, H, h, i) for i in range(9)]
    k = next((k for k in ks if k != ks[0]), None)
    print(f"k-drbg-{name} 99 {q} 1 {x(h)} => {ks[0]}" + f"\nk-drbg-{name} 99 {q} 1 {x(h)} {ks[0]} => {k}" * bool(k))

if sys.argv[3:] == ["ecdsa"]:
    sys.exit([small() for _ in range(int(sys.argv[2]))] and 0)
# First what has no loop, or a short one: every k in a group of order 11, and requests within a short interval.
for k in range(1, 11):
    r = pow(9, k, 67) % 11
    s = (5 + 3 * r) * pow(k, -1, 11) % 11
    print(f"given-DSA 67 11 9 3 x50 {k} => {r} {s} b{int(r * s > 0)}")
q = ec.SECP256R1().group_order
r, s = utils.decode_dss_signature(ec.derive_private_key(1, ec.SECP256R1()).sign(b"", ec.ECDSA(hashes.SHA256(), True)))
h = hashlib.sha256().digest()
print(f"k-drbg-SHA-256 1 {q} 1 {x(h)} => {(bits2int(q, h) + r) * pow(s, -1, q) % q}")
# A point of order 13, taken with q = 17: 13 G is at infinity, and 2 G is (5, 2).
print(f"plain-prime-SHA-1 11 1 6 2 7 17 3 x 13 2 => 5 {(bits2int(17, hashlib.sha1().digest()) + 15) * 9 % 17}")
for _ in range(int(sys.argv[2])):
    conversions(); signatures(); steps(False)
    if ecdsa:
        small()
for _ in range(int(sys.argv[2])):
    with contextlib.suppress(TimeoutError):
        steps(True)
