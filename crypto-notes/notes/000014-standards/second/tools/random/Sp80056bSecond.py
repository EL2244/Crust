#!/usr/bin/env python3
"""Sp80056bSecond.py SEED COUNT: vectors on random inputs and at the ends of each range. OAEP, the MACs and the primes
come from the package PyCryptodome, and the rest follows the steps of the text one by one."""
import hashlib, random, sys
from decimal import Decimal, getcontext
from fractions import Fraction
from math import gcd, isqrt, lcm
from Crypto.Cipher import AES, PKCS1_OAEP
from Crypto.Hash import CMAC, HMAC, KMAC128, KMAC256, SHA1, SHA256, SHA384, SHA512, SHA3_256
from Crypto.PublicKey import RSA
from Crypto.Signature.pss import MGF1
from Crypto.Util.number import isPrime
rng, count = random.Random(int(sys.argv[1])), int(sys.argv[2])
x = lambda s: "x" + s.hex()
b = lambda s: "b" + "".join(f"{c:08b}" for c in s)
some = lambda lo, hi: rng.randbytes(rng.randint(lo, hi))
show = lambda *a: print(*a)
getcontext().prec = 60

def prime(lo, hi, e=1):
    while not (isPrime(p := rng.randrange(lo, hi) | 1) and gcd(p - 1, e) == 1):
        pass
    return p

def ES(n):
    t, ln2 = n * Decimal(2).ln(), Decimal(2).ln()
    return 8 * round((Decimal("1.923") * (t * t.ln() ** 2) ** (Decimal(1) / 3) - Decimal("4.69")) / ln2 / 8)

def C1(n, e, d, gs):
    m = d * e - 1
    if m % 2 or m == 0:
        return "fail"
    t, r = 0, m
    while r % 2 == 0:
        t, r = t + 1, r // 2
    for g in gs:
        y = pow(g, r, n)
        if y in (1, n - 1):
            continue
        for _ in range(t):
            z = y * y % n
            if z == 1:
                return f"{gcd(y - 1, n)} {n // gcd(y - 1, n)}"
            if z == n - 1:
                break
            y = z
    return "fail"

def C2(n, e, d):
    a = (d * e - 1) * gcd(n - 1, d * e - 1)
    m, r = divmod(a, n)
    if m + 1 == 0 or (B := Fraction(n - r, m + 1) + 1).denominator != 1 or B * B <= 4 * n:
        return "fail"
    B = int(B)
    return f"{(B + Y) // 2} {(B - Y) // 2}" if (Y := isqrt(B * B - 4 * n)) ** 2 == B * B - 4 * n else "fail"

def formats(e, d, p, q):
    return [f"0 {p * q} {d}", f"1 {p} {q} {d}", f"2 {p * q} {e} {d} {p} {q} {d % (p - 1)} {d % (q - 1)} {pow(q, -1, p)}"]

for n in [0, 1, 2, 1961, 1962, 2046, 2047, 2048, 2050, 3072, 4096, 6144, 8192, 13910, 13911, 14995] + \
        [rng.randrange(2, 16000) for _ in range(count)]:
    show("strength", n, "=>", min(256, max(104, ES(n))) if n else 104, f"b{int(n % 2 == 0 and n >= 2048)}")
for n in 0, 1, 2, 255, 256, 65535, 65536, rng.getrandbits(2048):
    show("len", n, "=>", max(1, n.bit_length()), -(-max(1, n.bit_length()) // 8))
for k, out in (0, "b"), (2, "b10"), (3, "b101"), (4, "b1011"), (5, "b1011"):
    show("T", k, "b1011 =>", out)
for F in range(3):
    for D in range(3):
        show("allows", F, D, "=>", f"b{int(F == 1 or D == 1)}")
for _ in range(count):
    k, n, S = rng.randrange(40), rng.randrange(1, 10 ** rng.randint(1, 9)), some(0, 40)
    a = rng.randrange(3 * n)
    show("inverse", a, n, "=>", pow(a, -1, n) if gcd(a, n) == 1 and n > 1 else "fail")
    show("power", a, k, n, "=>", pow(a, k, n))
    show("power", a, k, 0, "=>", a ** k)
    show("BS2I", x(S), "=>", int.from_bytes(S))
    show("I2BS", len(S), int.from_bytes(S), "=>", x(S))
    show("I2BS", len(S), 256 ** len(S), "=> fail")
    # Recovery on small numbers, whether or not they meet the assumptions.
    p, q, e = prime(3, 3000), prime(3, 3000), rng.choice([1, 3, 5, 7, 17])
    n = rng.choice([p * q, p * q, p * q * 3, p, rng.randrange(1, 50)])
    d = pow(e, -1, lcm(p - 1, q - 1)) if gcd(e, lcm(p - 1, q - 1)) == 1 and rng.random() < .7 else rng.randrange(9)
    gs = [rng.choice([0, 1 % n, n - 1, rng.randrange(n)]) for _ in range(rng.choice([1, 4, 100, 101]))]
    show("recover", n, e, d, *gs, "=>", C1(n, e, d, gs[:100]))
    show("recover", n, e, d, "=>", C2(n, e, d))
show("recover 91 5 5", *[1] * 99, "2 => 7 13")
show("recover 91 5 5", *[1] * 100, "2 => fail")

HASHES = {"SHA-1": SHA1, "SHA-256": SHA256, "SHA-384": SHA384, "SHA-512": SHA512, "SHA3-256": SHA3_256}
for _ in range(count):
    bits = rng.randint(140, 700)
    e = rng.choice([3, 17, 65537])
    p, q = prime(2 ** (bits - 1), 2 ** bits, e), prime(2 ** (bits - 9), 2 ** bits, e)
    n, d = p * q, pow(e, -1, lcm(p - 1, q - 1))
    k, keys = (n.bit_length() + 7) // 8, formats(e, d, p, q)
    for m in 0, 1, 2, rng.randrange(n), n - 2, n - 1, n, n + 2:
        show("RSAEP", n, e, m, "=>", pow(m, e, n) if 1 < m < n - 1 else "fail 7")
        show("RSADP", m, rng.choice(keys), "=>", pow(m, d, n) if 1 < m < n - 1 else "fail 7")
    z, string = rng.randrange(2, n - 1), lambda v: x(v.to_bytes(k))
    refused = [string(v) for v in (0, 1, n - 1, n, 256 ** k - 1)]
    show("GENERATE", n, e, *refused, string(z), "=>", string(z), string(pow(z, e, n)))
    show("GENERATE", n, e, *refused, "=> fail 8")
    show("RECOVER", string(pow(z, e, n)), rng.choice(keys), "=>", string(z))
    for C in refused + ["x", x(bytes(k) + b"\5"), x(bytes(k - 2) + b"\5")]:
        show("RECOVER", C, rng.choice(keys), "=> fail 9")
    (s, H), (t, G) = rng.choice(list(HASHES.items())), rng.choice(list(HASHES.items()))
    seed, size = some(0, 90), rng.choice([0, 1, G.digest_size, G.digest_size + 1, rng.randrange(300)])
    show(f"MGF-{t}", len(seed) + 4, x(seed), size, "=>", x(MGF1(seed, size, G)))
    show(f"MGF-{t}", len(seed) + 3, x(seed), size, "=>", "fail 12" if size else "x")
    show(f"MGF-{t}", len(seed), x(seed + b"a"), 0, "=> fail 12")
    show(f"MGF-{t} 99 x", 2 ** 32 * G.digest_size + 1, "=> fail 12")
    room, A, seed = k - 2 * H.digest_size - 2, some(0, 30), rng.randbytes(H.digest_size)
    show(f"encrypt-{s}-{t} 999", n, e, x(bytes(max(0, room + 1))), x(A), x(seed), "=> fail 11 fail 11")
    if room >= 0:
        cipher = PKCS1_OAEP.new(RSA.construct((n, e, d, p, q)), H, lambda u, v: MGF1(u, v, G), A, lambda _: seed)
        for K in b"", bytes(room), some(0, room):
            C = cipher.encrypt(K)
            show(f"encrypt-{s}-{t} 999", n, e, x(K), x(A), x(seed), "=>", x(C), x(K), x(C), "x")
            show(f"decrypt-{s}-{t} 999", x(C), x(A), rng.choice(keys), "=>", x(K), x(K), x(C), "x")
        show(f"decrypt-{s}-{t} 999", x(C), x(A + b"a"), keys[2], "=> fail 9 fail 9")
        show(f"decrypt-{s}-{t} 9", x(C), x(A), keys[2], "=> fail 12 fail 12")
        show(f"encrypt-{s}-{t} 9", n, e, "x", x(A), x(seed), "=> fail 12 fail 12")
        show(f"encrypt-{s}-{t} 999", n, e, "x", x(A), "-1 => fail 8 fail 8")
    # The schemes, with their refusals.
    IU, IV, N, Z, C = some(1, 9), some(1, 9), some(1, 30), z.to_bytes(k), pow(z, e, n).to_bytes(k)
    method = f"x01 {x(IU)} {x(IV)} x 160 9999"
    kdm = lambda Z, U, V: x(hashlib.sha1(b"\0\0\0\1" + Z + b"\1" + IU + U + IV + V).digest()) + f" {x(U)} {x(V)}"
    show("KAS1-U-OneStep-SHA-1", n, e, x(Z), x(N), method, "=>", kdm(Z, C, N))
    show("KAS1-V-OneStep-SHA-1", x(C), x(N), keys[2], method, "=>", kdm(Z, C, N))
    show("KAS1-U-OneStep-SHA-1", n, e, x(Z), -1, method, "=> fail 13")
    show("KAS1-U-OneStep-SHA-1", n, e, -1, -1, method, "=> fail 8")
    show("KAS1-V-OneStep-SHA-1", x(C), x(N), keys[2], method[:-3], "=> fail 14")
    show("KAS2-U-OneStep-SHA-1", n, e, x(Z), -1, keys[0], method, "=> fail 13")
    show("KAS2-U-OneStep-SHA-1", n, e, -1, "x", keys[0], method, "=> fail 8")
    show("KAS2-V-OneStep-SHA-1", n, e, -1, "x", keys[0], method, "=> fail 9")
    # Tags.
    K, data, L, S = rng.randbytes(32), some(0, 200), rng.randint(8, 64), some(0, 9)
    macs = {"HMAC-" + s: (K, HMAC.new(K, data, H).digest()),
            "KMAC128": (K, KMAC128.new(key=K, data=data, mac_len=L, custom=S).digest()),
            "KMAC256": (K, KMAC256.new(key=K, data=data, mac_len=L, custom=S).digest())}
    macs |= {f"CMAC-{8 * v}": (K[:v], CMAC.new(K[:v], data, AES).digest()) for v in (16, 24, 32)}
    for name, (key, tag) in macs.items():
        cut = rng.randint(0, 8 * len(tag))
        show(f"tag-{name}", 8 * L, x(S), cut, x(key), x(data), "=>", b(tag)[:cut + 1])
        show(f"tag-{name}", 8 * L, x(S), 8 * len(tag) + 1, x(key), x(data), "=> fail")
    show("tag-CMAC-128 0 x 64", x(K[:17]), x(data), "=> fail")
    TU, TV, EU, EV = (some(0, 9) for _ in range(4))
    tagU = HMAC.new(K[:20], b"KC_2_U" + IU + IV + EU + EV + TU, SHA256).digest()[:8]
    tagV = HMAC.new(K[:20], b"KC_2_V" + IV + IU + EV + EU + TV, SHA256).digest()[:8]
    line = lambda D, P, IU, K, tag: f"confirm-HMAC-SHA-256 0 x {D} {P} 20 8 {x(IU)} {x(IV)} {x(TU)} {x(TV)} {x(K)} {x(EU)} {x(EV)} {tag} =>"
    show(line(2, 0, IU, K, x(tagV)), x(tagU), x(K[20:]))
    show(line(2, 1, IU, K, x(tagU)), x(tagV), x(K[20:]))
    show(line(2, 1, IU, K, x(tagV)), x(tagV), "fail 16")
    show(line(2, 1, b"", K, -1), "fail")
    show(line(1, 1, b"", K[:19], -1), "fail 15 fail 15")
    # FixedInfo.
    w, D, E = rng.randint(5, 33), some(0, 31), some(0, 31)
    counted = lambda D: f"{len(D):0{w}b}" + b(D)[1:]
    show(f"concatenation b101 {w} {x(D)} fail {w} x fail b1 fail {w} {x(E)} fail {w} {x(D)} fail =>",
         "b101" + counted(D) + counted(b"") + "1" + counted(E) + counted(D))
show("concatenation b1 fail b fail b1 fail fail fail => fail")
show("asn1 x0500 x0401aa x0401bb -1 -1 => x30080500" "0401aa0401bb")
show("asn1 x0500 x0401aa x0401bb x8001cc x8101dd => x300e0500" "0401aa0401bb8001cc8101dd")
for name, top, keys, out in ("HMAC-SHA-1", 256, None, 160), ("HMAC-SHA3-512", 256, None, 512), ("KMAC128", 128, None, 300), \
        ("KMAC256", 256, None, 300), ("CMAC-128", 128, 128, 128), ("CMAC-192", 192, 192, 128), ("CMAC-256", 256, 256, 128):
    for s in 111, 112, top, top + 1:
        for mu in s - 1, s, 128, 192, 256, 512, 513:
            for tag in 63, 64, out, out + 1:
                ok = 112 <= s <= top and (mu == keys if keys else s <= mu <= 512) and 64 <= tag <= out
                show(f"approved-{name} 300 {s} {mu} {tag} => b{int(ok)}")

# Generation and validation, with one fault at a time.
lo, hi, e = isqrt(2 ** 2047) + 1, 2 ** 1024, prime(2 ** 19, 2 ** 20)
p, q = prime(lo, hi, e), prime(lo, hi, e)
n, L = p * q, lcm(p - 1, q - 1)
d = pow(e, -1, L)
dP, dQ, qInv, keys = d % (p - 1), d % (q - 1), pow(q, -1, p), formats(e, d, p, q)
for i, K in enumerate(keys):
    show("generate 112 2048 0", e, i, n - 2, -1, 7, 11, -1, e + 1, q, -1, p, q, "=>", n, e, K)
    show("generate 112 2048 1 20", i, 2, 2 ** 19 + 1, 7, 11, e, p, q, "=>", n, e, K)
    for m in 1, n - 1:
        show("generate 112 2048 0", e, i, m, -1, p, q, "=> fail 3")
        show("validate", m, "112 2048 2 0", n, e, K, "=> fail 3")
    show("generate 112 2048 0", e, i, 2, -1, p, q + 2 + 2 * isPrime(q + 2), "=> fail 3")
    show("generate 112 2048 0", e, i, 2, "-1 -1 -1 => fail 6")
    show("generate 112 2048 1 20", i, 2, 2 ** 20 + 1, p, q, "=> fail 8")
    for s, nBits, out in (111, 2048, 0), (257, 15000, 0), (113, 2048, 1), (112, 1960, 1), (112, 1962, 4), (256, 13910, 1), (120, 2300, 4), (112, 2049, 4):
        show("validate -1", s, nBits, "2 0", n, e, K, "=> fail", out)
        if out < 2:
            show("generate", s, nBits, 0, e, i, 2, "=> fail", out)
    for kind, v in (0, 65535), (0, 65538), (0, 2 ** 256 + 1), (1, 16), (1, 257):
        show("validate -1 112 2048", kind, v, n, e, K, "=> fail 2")
        show("generate 112 2048", kind, v, i, 2, "=> fail 2")
    show("validate -1 112 2048 2 0", n, 65535, K, "=> fail 2")
    for kind, v in (0, e + 2), (1, 19), (1, 21):
        show("validate -1 112 2048", kind, v, n, e, K, "=> fail 4")
    show("validate -1 112 2048 2 0", n + 2, e, K, "=> fail 4")
    show("validate 2 112 2048 0", e, n, e, K, "=> 1")
show("generate 112 2048 0", e, 2, 2, -1, p, p * 3, "=> fail 6")
show("validate -1 112 2048 2 0", n, e, 0, n, d + 2, "=> fail 5")
show("validate -1 112 2048 2 0", n, e, 0, n, d + L, "2 3 5 7 11 13 => fail 4")
show("validate -1 112 2048 2 0", n, e, 1, p, q, d + 2, "=> fail 4")
for kind, v, out in (0, e, "fail 4"), (1, 20, "fail 4"), (2, 0, 1):
    show("validate -1 112 2048", kind, v, n, e, 2, n, e + 2, d, p, q, dP, dQ, qInv, "=>", out)
for parts in (dP + p - 1, dQ, qInv), (dP + 2, dQ, qInv), (dP, dQ + q - 1, qInv), (dP, dQ + 2, qInv), (dP, dQ, qInv + p), (dP, dQ, qInv + 1):
    show("validate -1 112 2048 2 0", n, e, 2, n, e, d, p, q, *parts, "=> fail 4")
near = prime(p - 2 ** 924, p, e)
apart = prime(p - 2 ** 924 - 2 ** 900, p - 2 ** 924, e)
small, large = prime(lo - 2 ** 900, lo, e), prime(hi - 2 ** 900, hi, e)
composite = prime(2 ** 511 + 2 ** 510 + 2 ** 509, 2 ** 512) * prime(2 ** 511 + 2 ** 510 + 2 ** 509, 2 ** 512)
for u, v, out in (p, near, "fail 4"), (p, apart, 1), (small, large, "fail 4"), (large, small, "fail 4"), \
        (prime(lo, lo + 2 ** 900, e), large, 1), (prime(hi, hi + 2 ** 900, e), q, "fail 4"), (p, composite, "fail 4"), (composite, p, "fail 4"):
    show("validate -1 112 2048 2 0", u * v, e, 1, u, v, pow(e, -1, lcm(u - 1, v - 1)), "=>", out)
