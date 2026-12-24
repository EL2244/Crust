#!/usr/bin/env python3
"""Sec1.py SEED COUNT: vectors on random inputs. OpenSSL, through the package cryptography, gives the hash functions,
ciphers, signatures and shared secrets on the prime curves. The rest is computed on small curves."""
import hashlib, hmac, math, random, sys
from cryptography.hazmat.primitives import cmac, hashes, keywrap, serialization as ser
from cryptography.hazmat.primitives.asymmetric import ec, utils
from cryptography.hazmat.primitives.ciphers import Cipher, algorithms, modes
from cryptography.hazmat.primitives.kdf.x963kdf import X963KDF
import BinaryField as B
from Domain import add, curve, mul, name, neg, points, show, size

rng = random.Random(int(sys.argv[1]))
x = lambda b: "fail" if b is None else "x" + b.hex()
SHA = [hashes.SHA1, hashes.SHA224, hashes.SHA256, hashes.SHA384, hashes.SHA512]
small = lambda M: int.from_bytes(b"\1" + M, "big") % 251 if len(M) < 12 else None
clog2 = lambda v: max(v - 1, 0).bit_length()
is_prime = lambda n: n > 1 and all(n % d for d in range(2, math.isqrt(n) + 1))
length = lambda K: (clog2(size(K)) + 7) // 8
MACS = [(0, 20), (0, 10), (1, 14), (1, 28), (2, 16), (2, 32), (3, 24), (3, 48), (4, 32), (4, 64), (16,), (24,), (32,)]
key_length = lambda i: MACS[i][0] if i > 9 else SHA[MACS[i][0]].digest_size

def tag(i, K, M):
    if i < 10:
        return hmac.digest(K, M, SHA[MACS[i][0]].name)[:MACS[i][1]]
    c = cmac.CMAC(algorithms.AES(K))
    c.update(M)
    return c.finalize()

def cipher(i, K, M, decrypt=False):
    if i == 0:
        return bytes(a ^ b for a, b in zip(K, M))
    if not M or i < 4 and len(M) % 16:
        return None
    c = Cipher(algorithms.AES(K), (modes.CBC if i < 4 else modes.CTR)(bytes(16)))
    return (c.decryptor() if decrypt else c.encryptor()).update(M)

def unwrap(K, W):
    try:
        return keywrap.aes_key_unwrap(K, W)
    except (keywrap.InvalidUnwrap, ValueError):
        return None

wrap = lambda K, C: keywrap.aes_key_wrap(K, C) if len(C) >= 16 and len(C) % 8 == 0 else None

def symmetric():
    h, M, l = rng.randrange(5), rng.randbytes(rng.choice([0, 8, 16, 24, 48, rng.randrange(70)])), rng.randrange(1, 150)
    print(f"hash {h} {x(M)} =>", SHA[h].block_size, 2 ** (61 if h < 3 else 125) - 1, x(hashlib.new(SHA[h].name, M).digest()))
    print(f"kdf {h} {x(M)} {l} {x(M[:5])} =>", x(X963KDF(SHA[h](), l, M[:5]).derive(M)))
    for i in range(13):
        K = rng.randbytes(key_length(i))
        D = tag(i, K, M)
        print(f"tag {i} {x(K)} {x(M)} => {x(D)}\ncheck {i} {x(K)} {x(M)} {x(D)} => 1\ncheck {i} {x(K)} {x(M)} {x(D[1:])} => 0")
    for i in range(7):
        K = rng.randbytes([len(M), 16, 24, 32, 16, 24, 32][i])
        print(f"encrypt {i} {x(M)} {x(K)} => {x(cipher(i, K, M))}\ndecrypt {i} {x(M)} {x(K)} => {x(cipher(i, K, M, True))}")
    for i in range(3):
        K = rng.randbytes(16 + 8 * i)
        print(f"wrap {i} {x(K)} {x(M)} => {x(wrap(K, M))}\nunwrap {i} {x(K)} {x(M)} => fail")
        if wrap(K, M):
            print(f"unwrap {i} {x(K)} {x(wrap(K, M))} => {x(M)}\nunwrap {i} {x(K)} {x(wrap(K, M) + M[:1])} => fail")

def conversions():
    l = rng.randrange(30)
    v = rng.randrange(2**l)
    M = v.to_bytes((l + 7) // 8, "big")
    bits = lambda v, l: "b" + format(v, f"0{l}b") * (l > 0)
    print(f"bits-octets {bits(v, l)} => {x(M)}\noctets-bits {x(M)} => {bits(v, 8 * len(M))} {v}")
    print(f"integer-octets {v} {len(M) + 1} => x00{M.hex()}\nclog2 {v} => {clog2(v)}\nclog2 {2**l} => {l}")
    K = rng.choice([(251,), (257,), (65521,), (3, 3), (7, 3), (9, 3), (13, 27), (17, 9)])
    a, S = rng.randrange(size(K)), rng.choice([rng.randrange(256 ** length(K)), size(K) - 1, size(K)])
    print(f"element-octets {name(K)} {a} => {x(a.to_bytes(length(K), 'big'))} {a}")
    print(f"octets-element {name(K)} {x(S.to_bytes(length(K), 'big'))} =>", S if S < size(K) else "fail")
    q, n = rng.randrange(999), rng.randrange(1, 20)
    print(f"cofactor {q} {n} =>", max(h for h in range(1200) if h * n - q - 1 < 0 or (h * n - q - 1) ** 2 <= 4 * q))
    n = rng.randrange(2, 40)
    m = clog2(n - 1) + rng.randrange(3)
    draws = [2**m - 1, rng.randrange(2**m), 0]
    b = next(b for b in draws if b < 2**m // (n - 1) * (n - 1))
    print(f"random {n} {m}", *(bits(b, m) for b in draws), "=>", 1 + b % (n - 1))
    print(f"random {n} {m} fail {bits(0, m)} => fail")

def domain():
    """A small curve with a point of odd prime order."""
    K = rng.choice([(13,), (17,), (31,), (37,), (3, 3), (5, 5)])
    E = curve(rng, K)
    Ps = points(E)
    n = max(d for d in range(1, len(Ps) + 1) if len(Ps) % d == 0 and (d == 1 or is_prime(d)))
    h = len(Ps) // n
    G = mul(E, h, rng.choice(Ps))
    return (K, E, Ps, G, n, h) if n > 4 and G else domain()

def bit(K, P):
    return P[1] % 2 if len(K) == 1 else B.mul(*K, P[1], B.inverse(*K, P[0])) % 2

def lift(K, Ps, u, t):
    """The point with the first coordinate u and the bit t, where a point of order 2 answers to both bits."""
    found = [P for P in Ps[1:] if P[0] == u]
    return found and (found[0] if len(found) == 1 or bit(K, found[0]) == t else found[1])

def on_small():
    K, E, Ps, G, n, h = domain()
    q, T = size(K), f"{name(K)} {E[1]} {E[2]} {show(G)} {n} {h}"
    first = lambda P: "fail" if P is None else P[0]
    octet = lambda P: x(P and bytes([P[0]]))
    d, d2, e, e2 = (rng.randrange(1, n) for _ in range(4))
    print(f"keypair {T} {d} => {d} {show(mul(E, d, G))}\nencode {T} fail => x00 x00\ndecode {T} x00 => 1 fail")
    print(f"validate {T} fail => 0 0\nvalidate {T} {G[0] + q} {G[1]} => 0 0\nvalidate {T} {G[0]} {G[1] + q} => 0 0")
    for M in b"", b"\1", b"\2", bytes([4, G[0]]), bytes([1, G[0]]), bytes([2, q]), bytes([2, *G]), bytes([4, *G, 0]), \
             bytes([4, G[0] + q, G[1]]), bytes([4, G[0], G[1] + q]):
        print(f"decode {T} {x(M)} => fail")
    for P in rng.sample(Ps[1:], 3) + [P for P in Ps[1:] if P == neg(E, P)]:
        print(f"encode {T} {show(P)} => x{2 + bit(K, P):02x}{P[0]:02x} x04{P[0]:02x}{P[1]:02x}")
        print(f"decode {T} x04{P[0]:02x}{P[1]:02x} => 1 {show(P)}\nvalidate {T} {show(P)} => 1", int(mul(E, n, P) is None))
        print(f"dh {T} {d} {show(P)} =>", first(mul(E, d, P)), first(mul(E, h * d, P)))
        R = P[0], (P[1] + 1) % q
        if R not in Ps:
            print(f"decode {T} x04{R[0]:02x}{R[1]:02x} => fail\nvalidate {T} {show(R)} => 0 0")
    for u in range(8):
        for t in 0, 1:
            print(f"decode {T} x{2 + t:02x}{u:02x} =>", "1 " + show(lift(K, Ps, u, t)) if lift(K, Ps, u, t) else "fail")
    half = (clog2(n) + 1) // 2
    bar = lambda Q: Q[0] % 2**half + 2**half
    Q1, Q2 = rng.choice(Ps), rng.choice(Ps[1:])
    z = mul(E, h * ((d2 + bar(mul(E, d2, G)) * d) % n), add(E, Q2, mul(E, bar(Q2), Q1)))
    print(f"bar {T} {show(Q2)} => {bar(Q2)}\nmqv {T} {d} {d2} {show(Q1, Q2)} => {octet(z)}\nmqv {T} {d} {d2} {show(Q2)} fail => fail")
    kdf = lambda P, l, info: P and X963KDF(hashes.SHA1(), l, info).derive(bytes([P[0]]))
    print(f"agree-mqv {T} 0 {d} {d2} {show(Q1, Q2)} x01 5 =>", x(kdf(z, 5, b"\1")))
    for c in 0, 1:
        z, C = mul(E, h**c * d, Q2), rng.randbytes(16)
        W = z and wrap(kdf(z, 24, b"\7"), C)
        print(f"agree-dh {T} 0 {c} {d} {show(Q2)} x07 3 1 {x(C)} => {x(kdf(z, 3, bytes([7])))} {x(W)} fail")
        if W:
            print(f"agree-dh {T} 0 {c} {d} {show(Q2)} x07 0 1 {x(W)} => x {x(wrap(kdf(z, 24, bytes([7])), W))} {x(C)}")
    S = rng.randbytes(rng.randrange(1, 3))
    print(f"select-point {T} {x(S)} 13 => fail")
    for start in 1, rng.choice([128, 255, 256, 2**15, 2**16]):
        for c in range(start, start + 99):
            C = c.to_bytes((c.bit_length() + 7) // 8, "big")
            t = int.from_bytes(hashlib.sha1(b"Base point\1" + C + S).digest(), "big") % (2 * q)
            if R := lift(K, Ps, t % q, t // q):
                print(f"select-point{'-from' * (start > 1)} {T} {x(S)} 0", *[start] * (start > 1), f"=> 1 {show(mul(E, h, R))}")
                break
    for r in range(q):
        root = next((b for b in range(q) if (b * b * r - d**3) % q == 0), "fail")
        print(f"coefficient {name(K)} {d % q} {r} =>", (root if d % q and r and (4 * r + 27) % q else "fail") if q % 2 else r or "fail")
    for K in K, rng.choice([(257,), (65521,), (9, 3), (17, 9)]):
        q = size(K)
        m, g = clog2(q), 8 * len(S)
        s = (m - 1) // 8
        r = sum(small(((int.from_bytes(S, "big") + j) % 2**g).to_bytes(len(S), "big")) << 8 * (s - j) for j in range(s + 1))
        r %= 2 ** (m - q % 2)
        for a in 0, rng.randrange(q):
            b = r or "fail"
            if q % 2:
                b = next((b for b in range(q) if (b * b * r - a**3) % q == 0), "fail") if a and r and (4 * r + 27) % q else "fail"
            print(f"select-curve {x(S)} {name(K)} 13 {a} => {b}")
    ecdsa(E[0], E, Ps, G, n, h, T, d)
    # With a wrong n, some multiples of G are the point at infinity.
    ecdsa(E[0], E, Ps, G, 41, h, f"{name(E[0])} {E[1]} {E[2]} {show(G)} 41 {h}", (d - 1) % 40 + 1)
    ecies(E[0], E, Ps, G, n, h, T, d)

def ecdsa(K, E, Ps, G, n, h, T, d):
    M, Q, inv = rng.randbytes(3), mul(E, d, G), lambda v: pow(v, -1, n)
    integer = lambda M: small(M) >> 8 - clog2(n)
    e, least = integer(M), rng.randrange(3)
    print(f"integer {T} {x(bytes([small(M)]))} => {e}\ninteger {T} x => 0")
    ks = list(range(1, n))
    rng.shuffle(ks)
    R = lambda k: (mul(E, k, G) or [0])[0] % n
    good = [k for k in ks if R(k) and R(k) >= least and (e + R(k) * d) % n]
    ks.sort(key=good.__contains__)
    for k in good[1:]:
        print(f"sign {T} 13 {d} {x(M)} {least} {k} => {R(k)}", inv(k) * (e + R(k) * d) % n)
    if good:
        r, s = R(good[0]), inv(good[0]) * (e + R(good[0]) * d) % n
        print(f"sign {T} 13 {d} {x(M)} {least}", *ks, f"=> {r} {s}\nsign {T} 13 {d} {x(bytes(12))} {least}", *ks, "=> fail")
        print(f"verify {T} 13 {show(Q)} {x(bytes(12))} {r} {s} => 0\nrecover {T} 13 {x(bytes(12))} {r} {s} {show(Q)} => fail fail")
        for a, b in (r - n, s), (r + n, s), (r, s - n), (r, s + n), (0, s), (r, 0):
            print(f"verify {T} 13 {show(Q)} {x(M)} {a} {b} => 0")
    for r in range(1, n) if mul(E, n, G) is None else []:
        s = rng.choice([1, n - 1, rng.randrange(1, n)])
        X = mul(E, (e + r * d) * inv(s) % n, G)
        for op in f"verify {T} 13 {show(Q)}", f"verify-own {T} 13 {d}":
            print(f"{op} {x(M)} {r} {s} =>", int(X is not None and X[0] % n == r))
        print(f"verify {T} 13 {show(Q)} {x(M)} {r} {s + n} => 0")
        Rs = [lift(K, Ps, r + j * n, 0) for j in range(h + 1)]
        Qs = [mul(E, inv(r), add(E, mul(E, s, P), neg(E, mul(E, e, G))))
              for R0 in Rs if R0 and mul(E, n, R0) is None for P in (R0, neg(E, R0))]
        print(f"recover {T} 13 {x(M)} {r} {s} {show(Q)} =>", f"1 {show(Q)}" if Q in Qs else "fail", f"1 {show(Qs[0])}" if Qs else "fail")
    ks.sort(key=lambda k: R(k) > 0)
    k, s = next((k for k in ks if R(k)), None), rng.randrange(1, n)
    if k and mul(E, n, G):
        print(f"self-sign {T} 13 {x(bytes(10))} {s}", *ks, "=> fail")
    elif k:
        M2 = M + bytes([R(k), s])
        d2 = inv(R(k)) * (s * k - integer(M2)) % n
        found = d2 and mul(E, k, G)[0] // n <= h  # on a small curve, j <= h may not reach the point
        print(f"self-sign {T} 13 {x(M)} {s}", *ks, "=>", f"{x(M2)} {d2} {show(mul(E, d2, G))}" if found else "fail")
        print(f"self-sign {T} 13 {x(bytes(10))} {s}", *ks, "=> fail")

def ecies(K, E, Ps, G, n, h, T, d):
    for enc in range(7):
        mac, c, compress, old, k = rng.randrange(13), *(rng.randrange(2) for _ in range(3)), rng.randrange(1, n)
        M, I1, I2, S = rng.randbytes(rng.choice([16, 32, 5])), rng.randbytes(2), rng.randbytes(2), f"{T} 2 {mac} {enc} {c} {compress} {old}"
        def seal(R, z):
            l = [len(M), 16, 24, 32, 16, 24, 32][enc]
            keys = X963KDF(hashes.SHA256(), l + key_length(mac), I1).derive(bytes([z[0]]))
            EK, MK = (keys[-l:], keys[:-l]) if enc == 0 and not old else (keys[:l], keys[l:])
            EM = cipher(enc, EK, M)
            return EM and (bytes([2 + bit(K, R), R[0]] if compress else [4, *R]), EM, tag(mac, MK, EM + I2))
        z = mul(E, h**c * k * d, G)
        C = z and seal(mul(E, k, G), z)
        print(f"ecies-encrypt {S} {show(mul(E, d, G))} {x(M)} {x(I1)} {x(I2)} {k} =>", x(C and b"".join(C)))
        print(f"ecies-encrypt {S} fail {x(M)} x x {k} => fail\necies-parse {S} x => fail")
        if C:
            R, EM, D = C
            print(f"ecies-parse {S} {x(R + EM + D)} => {x(R)} {x(EM)} {x(D)}\necies-parse {S} {x(R + D)} => {x(R)} x {x(D)}")
            print(f"ecies-parse {S} {x(R + D[1:])} => fail\necies-parse {S} x05{(R + EM + D).hex()} => fail")
            print(f"ecies-decrypt {S} {d} {x(R + EM + D)} {x(I1)} {x(I2)} => {x(M)}")
            print(f"ecies-decrypt {S} {d} {x(R + EM + D)} {x(I1)} x => fail")
            R = rng.choice(Ps[1:])
            if z := mul(E, h**c * d, R):
                print(f"ecies-decrypt {S} {d} {x(b''.join(seal(R, z)))} {x(I1)} {x(I2)} =>", x(M if c or mul(E, n, R) is None else None))

def openssl():
    for nist, C in ("P-192", ec.SECP192R1), ("P-224", ec.SECP224R1), ("P-256", ec.SECP256R1), ("P-384", ec.SECP384R1), \
                   ("P-521", ec.SECP521R1), ("secp256k1", ec.SECP256K1):
        d, k, h, M = rng.randrange(1, C.group_order), rng.randrange(1, C.group_order), rng.randrange(5), rng.randbytes(9)
        U, V = ec.derive_private_key(d, C()), ec.derive_private_key(k, C()).public_key()
        Q, forms = U.public_key().public_numbers(), (ser.PublicFormat.CompressedPoint, ser.PublicFormat.UncompressedPoint)
        short, long = (V.public_bytes(ser.Encoding.X962, f) for f in forms)
        print(f"encode-{nist} {V.public_numbers().x} {V.public_numbers().y} => {x(short)} {x(long)}")
        print(f"dh-encoded-{nist} {d} {x(short)} => {x(U.exchange(ec.ECDH(), V))}")
        sig = U.sign(M, ec.ECDSA(SHA[h](), deterministic_signing=True))
        print(f"verify-der-{nist} {h} {Q.x} {Q.y} {x(M)} {x(sig)} => 1")
        print(f"verify-own-{nist} {h} {d} {x(M)}", *utils.decode_dss_signature(sig), "=> 1")

for _ in range(int(sys.argv[2])):
    conversions()
    on_small()
for _ in range(int(sys.argv[2]) // 2):
    symmetric()
for _ in range(int(sys.argv[2]) // 20):
    openssl()
