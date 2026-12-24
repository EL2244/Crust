#!/usr/bin/env python3
"""Rfc8017.py SEED COUNT: vectors on short keys from PyCryptodome and from Python's integers. The encoded messages
are also changed in one place each, and PyCryptodome decides whether they are refused."""
import math, random, sys
from Crypto.Cipher import PKCS1_OAEP, PKCS1_v1_5
from Crypto.Hash import MD2, MD5, SHA1, SHA224, SHA256, SHA384, SHA512, SHA3_256
from Crypto.PublicKey import RSA
from Crypto.Signature import pkcs1_15, pss
from Crypto.Util.number import isPrime
rng = random.Random(int(sys.argv[1]))  # the Mersenne Twister
HASHES = {"SHA-1": SHA1.new, "SHA-224": SHA224.new, "SHA-256": SHA256.new, "SHA-384": SHA384.new, "SHA-512": SHA512.new,
          "SHA-512/224": lambda x=b"": SHA512.new(x, "224"), "SHA-512/256": lambda x=b"": SHA512.new(x, "256"),
          "SHA3-256": SHA3_256.new}
x, nums = lambda s: "x" + s.hex(), lambda *v: " ".join(map(str, v))
xor = lambda a, b: bytes(c ^ d for c, d in zip(a, b))

def key(bits, u, e=None):
    """n, e, d, the second form, and the primes."""
    e = e or rng.choice([3, 17, 65537] if bits > 20 else [3, 5, 7])
    while True:
        r = []
        while len(r) < u:
            top = 2 ** (bits // u) if len(r) < u - 1 else 2 ** bits // math.prod(r)
            p = rng.randrange(top // 2, top) | 1
            if isPrime(p) and math.gcd(e, p - 1) == 1 and p not in r:
                r.append(p)
        rng.shuffle(r)
        n = math.prod(r)
        if n.bit_length() == bits:
            d = pow(e, -1, math.lcm(*(p - 1 for p in r)))
            second = r[:2] + [d % (r[0] - 1), d % (r[1] - 1), pow(r[1], -1, r[0])]
            for i in range(2, u):
                second += [r[i], d % (r[i] - 1), pow(math.prod(r[:i]), -1, r[i])]
            return n, e, d, second, r

def attempt(f, refused="fail"):
    try:
        return f()
    except (ValueError, TypeError):
        return refused

def changes(EM):
    """The string, and the string with one bit or octet changed."""
    yield EM
    for i in sorted({0, 1, min(2, len(EM) - 1), len(EM) - 1, rng.randrange(len(EM))}):
        yield EM[:i] + bytes([EM[i] ^ rng.choice([1, 2, 128, EM[i] or 1])]) + EM[i + 1:]

def valid(n, e, r):
    return len(r) > 1 and len(set(r)) == len(r) and all(isPrime(p) and p % 2 for p in r) and math.prod(r) == n \
        and 3 <= e < n and math.gcd(e, math.lcm(*(p - 1 for p in r))) == 1

def inverse(a, b, n):
    return (a * b - 1) % n == 0 if n else a * b == 1

def valid_second(e, s, r, d=None):
    p, q, dP, dQ, qInv = s[:5]
    exponent = lambda di, ri: inverse(e, di, ri - 1) if d is None else di == (d % (ri - 1) if ri > 1 else d)
    return s[:2] + s[5::3] == r and exponent(dP, p) and exponent(dQ, q) and (d or dP < p and dQ < q) and qInv < p and \
        inverse(q, qInv, p) and all(exponent(di, ri) and ti < ri and inverse(math.prod(r[:i + 2]), ti, ri)
                                    for i, (ri, di, ti) in enumerate(zip(s[5::3], s[6::3], s[7::3])))

for turn in range(int(sys.argv[2]) // 2):
    # Sections 2 to 5, with up to five primes
    u = rng.randrange(2, 6)
    n, e, d, second, r = key(rng.randrange(6 * u, 8 * u), u, rng.choice([5, 7, 11]))
    L, a = math.lcm(*(p - 1 for p in r)), rng.getrandbits(rng.randrange(1, 40))
    print(f"lengths {a + 1} => {(a + 1).bit_length()} {((a + 1).bit_length() + 7) // 8}\nlambda {nums(*r)} => {L}")
    print(f"congruent {a} {a - 6 * u} {u} => 1\ncongruent {a} {-u} {a + u + 1} => 0\ncongruent {a} {-a} {2 * a} => 1")
    print(f"SecondForm {nums(*second)} => {n} {u} {nums(*r)}",
          *(nums(*second[3 * i:3 * i + 2], math.prod(r[:i])) for i in range(2, u)))
    for v in (0, 1, 255, 256, a):
        print(f"I2OSP {v} {u - 2} => {attempt(lambda: x(v.to_bytes(u - 2, 'big'))) if v < 256 ** (u - 2) else 'fail'}")
        print(f"OS2IP {x(v.to_bytes(7, 'big'))} => {v}")
    for m in (0, 1, r[0], r[-1], n - 1, n, n + 1, rng.randrange(n), rng.randrange(n)):
        for op in "RSAEP", "RSAVP1":
            print(f"{op} {m} {n} {e} => {pow(m, e, n) if m < n else 'fail'}")
        for op in "RSADP", "RSASP1":
            print(*(f"{op} {m} {K} => {pow(m, d, n) if m < n else 'fail'}" for K in (nums(n, d), nums(*second))), sep="\n")
    # Valid keys, and keys with one component changed
    whole = [n, e, d] + second
    for i in range(-1, len(whole)):
        for step in (0,) if i < 0 else (1, L, rng.choice(r), rng.choice(r) - 1):
            w = [v + step * (i == j) for j, v in enumerate(whole)]
            (N, E, D), s = w[:3], w[3:]
            first = D < N and inverse(E, D, L)
            print(f"Valid {n} {E} {u} {nums(*r)} {N} {D} => {int(valid(n, E, r))} {int(N == n and first)}")
            print(f"Valid {N} {E} {u} {nums(*r)} {nums(*s)} => {int(valid(N, E, r))} {int(valid_second(E, s, r))}")
            if max(s[:2] + s[5::3]) < 999:
                R = s[:2] + s[5::3]
                good = valid(N, E, R) and D < N and inverse(E, D, math.lcm(*(p - 1 for p in R))) and valid_second(E, s, R, D)
                print(f"RSAPrivateKey-Valid {nums(*w)} => {int(good)}")

    # The schemes, with keys around the shortest that they take
    (h, H), (g, G) = list(HASHES.items())[turn % 8], rng.choice(list(HASHES.items()))
    hLen, mgf, name = H().digest_size, lambda s, l: pss.MGF1(s, l, G()), f"MGF1-{g}-{h}"
    seed = rng.randbytes(rng.randrange(70))
    for l in (0, 1, hLen - 1, hLen, hLen + 1, 3 * hLen + 2):
        print(f"MGF1-{h} {x(seed)} {l} => {x(pss.MGF1(seed, l, H()))}")
    for k in (2 * hLen + 1, 2 * hLen + 2, 2 * hLen + 2 + rng.randrange(20)):
        n, e, d, second, r = key(8 * k - rng.randrange(8), 2)
        K, P, S = RSA.construct((n, e, d, *r)), nums(n, e), nums(*rng.choice([(n, d), second]))
        label, seed, room = rng.randbytes(rng.randrange(3)), rng.randbytes(hLen), k - 2 * hLen - 2
        oaep = PKCS1_OAEP.new(K, H(), mgf, label, lambda _: seed)
        for M in (b"", rng.randbytes(max(room, 0)), rng.randbytes(room + 1), bytes(max(room, 0) // 2)):
            L = x(label) + " " if label or rng.randrange(2) else ""
            print(f"RSAES-OAEP-ENCRYPT-{name} {x(M)} {L}{x(seed)} {P} => {attempt(lambda: x(oaep.encrypt(M)))}")
            print(f"RSAES-OAEP-ENCRYPT-{name} {x(M)} {L}fail {P} => fail")
            DB = (H(label).digest() + bytes(max(0, room - len(M))) + b"\1" + M)[:k - hLen - 1]
            for Y, D in [(1, DB), (0, DB[:hLen] + bytes(len(DB) - hLen))] + [(0, DB[:hLen - 2] + D) for D in changes(DB[hLen - 2:])]:
                masked = xor(D, mgf(seed, len(D)))
                m = int.from_bytes(bytes([Y]) + xor(seed, mgf(masked, hLen)) + masked, "big")
                C = pow(m, e, n).to_bytes(k, "big")
                print(f"RSAES-OAEP-DECRYPT-{name} {x(C)} {L}{S} => {attempt(lambda: x(oaep.decrypt(C)))}")
        for C in (C[1:], b"\0" + C, n.to_bytes(k, "big")):
            print(f"RSAES-OAEP-DECRYPT-{name} {x(C)} {L}{S} => fail")
    for k in (10, 11, 12, rng.randrange(12, 40)):
        n, e, d, second, r = key(8 * k - rng.randrange(8), 2)
        K, P, S = RSA.construct((n, e, d, *r)), nums(n, e), nums(*rng.choice([(n, d), second]))
        for l in (0, max(k - 11, 0), k - 10, rng.randrange(k - 9)):
            M, PS = rng.randbytes(l), bytes(rng.randrange(1, 256) for _ in range(k - l - 3))
            draw = iter(PS)
            out = attempt(lambda: x(PKCS1_v1_5.new(K, lambda _: bytes([next(draw)])).encrypt(M)))
            print(f"RSAES-PKCS1-V1_5-ENCRYPT {x(M)} {x(PS)} {P} => {out}\nRSAES-PKCS1-V1_5-ENCRYPT {x(M)} fail {P} => fail")
            print(f"RSAES-PKCS1-V1_5-ENCRYPT {x(M)} {x(PS[:-1] + bytes(1))} {P} => 0")
            for EM in [*changes(b"\0\2" + PS + b"\0" + M), b"\0\2" + bytes([1]) * (k - 2)]:
                C = pow(int.from_bytes(EM, "big"), e, n).to_bytes(k, "big")
                out = attempt(lambda: PKCS1_v1_5.new(K).decrypt(C, None), None)
                if k == 11:  # the least length, from the text
                    out = b"" if EM[:2] == b"\0\2" and EM.find(0, 2) == 10 else None
                print(f"RSAES-PKCS1-V1_5-DECRYPT {x(C)} {S} => {'fail' if out is None else x(out)}")
        for C in (C[1:], b"\0" + C, n.to_bytes(k, "big")):
            print(f"RSAES-PKCS1-V1_5-DECRYPT {x(C)} {S} => fail")
    for room in (-1, 0, 1, rng.randrange(8), rng.randrange(99)):
        sLen = rng.choice([0, 1, hLen])
        emBits = 8 * hLen + 8 * sLen + 9 + room
        n, e, d, second, r = key(emBits + 1, 2)
        K, P, S = RSA.construct((n, e, d, *r)), nums(n, e), nums(*rng.choice([(n, d), second]))
        k, emLen, M, salt = (emBits + 8) // 8, (emBits + 7) // 8, rng.randbytes(rng.randrange(9)), rng.randbytes(sLen)
        scheme = pss.new(K, mask_func=mgf, salt_bytes=sLen, rand_func=lambda _: salt)
        check = lambda sig: attempt(lambda: scheme.verify(H(M), sig) or 1, 0)
        print(f"RSASSA-PSS-SIGN-{name} {sLen} {x(M)} {x(salt)} {S} => {attempt(lambda: x(scheme.sign(H(M))))}")
        print(f"RSASSA-PSS-SIGN-{name} {sLen} {x(M)} fail {S} => fail")
        digest = H(bytes(8) + H(M).digest() + salt).digest()
        DB = (bytes(emLen) + b"\1" + salt)[-(emLen - hLen - 1):]
        masked = xor(DB, mgf(digest, len(DB)))
        EM = bytes([masked[0] & 255 >> 8 * emLen - emBits]) + masked[1:] + digest + b"\xbc"
        print(f"clearLeft {8 * emLen - emBits} {x(masked)} => {x(EM[:len(DB)])}")
        print(f"EMSA-PSS-ENCODE-{name} {sLen} {x(M)} {emBits} {x(salt)} => {x(EM) if room >= 0 else 'fail'}")
        top = int.from_bytes(EM, "big")
        for m in [int.from_bytes(X, "big") for X in changes(EM)] + [top + 2 ** emBits, top ^ 1 << emBits - 1, top ^ 256 ** (hLen + sLen + 1)]:
            sig = pow(m, d, n).to_bytes(k, "big")
            print(f"RSASSA-PSS-VERIFY-{name} {sLen} {x(M)} {x(sig)} {P} => {check(sig)}")
            if m < min(n, 256 ** emLen):
                print(f"EMSA-PSS-VERIFY-{name} {sLen} {x(M)} {emBits} {x(m.to_bytes(emLen, 'big'))} => {check(sig)}")
        for b in range(8 * emLen - emBits):
            print(f"EMSA-PSS-VERIFY-{name} {sLen} {x(M)} {emBits} {x((top + 2 ** (emBits + b)).to_bytes(emLen, 'big'))} => 0")
        s = pow(top, d, n)
        for sig in (b"\0" + s.to_bytes(k, "big"), s.to_bytes(k, "big")[1:], (s + n).to_bytes(k + 1, "big")[-k:]):
            print(f"RSASSA-PSS-VERIFY-{name} {sLen} {x(M)} {x(sig)} {P} => {check(sig)}")
    M = rng.randbytes(rng.randrange(9))
    for h, H, tLen in ((h, H, hLen + (15 if hLen == 20 else 19)), ("md2", MD2.new, 34), ("md5", MD5.new, 34)):
        name = f"{h.lower().replace('-', '').replace('/', '')}-{h}"
        options = lambda n: (f"{h}-table 64 16 99 {n}", f" {x(M)} {x(H(M).digest())}") if "md" in h else (name, "")
        for k in (tLen + 10, tLen + 11, tLen + 11 + rng.randrange(9)):
            n, e, d, second, r = key(8 * k - rng.randrange(8), 2)
            scheme, P, S = pkcs1_15.new(RSA.construct((n, e, d, *r))), nums(n, e), rng.choice([(n, d), second])
            sig = attempt(lambda: scheme.sign(H(M)), None)
            EM = sig and pow(int.from_bytes(sig, "big"), e, n).to_bytes(k, "big")
            print("RSASSA-PKCS1-V1_5-SIGN-%s %s %s%s => %s" % (options(1 + len(S))[0], x(M), nums(*S), options(0)[1], x(sig) if sig else "fail"))
            print("EMSA-PKCS1-v1_5-ENCODE-%s %s %d%s => %s" % (options(2)[0], x(M), k, options(0)[1], x(EM) if sig else "fail"))
            sigs = [pow(int.from_bytes(X, "big"), d, n).to_bytes(k, "big") for X in changes(EM or bytes(k))]
            for X in sigs + [sigs[0][1:], b"\0" + sigs[0], n.to_bytes(k, "big")]:
                out = attempt(lambda: scheme.verify(H(M), X) or 1, 0) if sig or X not in sigs else "fail"
                print("RSASSA-PKCS1-V1_5-VERIFY-%s %s %s %s%s => %s" % (options(4)[0], x(M), x(X), P, options(0)[1], out))
