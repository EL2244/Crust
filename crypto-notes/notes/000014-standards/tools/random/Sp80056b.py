#!/usr/bin/env python3
"""Sp80056b.py SEED COUNT: vectors on random inputs. The package cryptography gives the factors and CRT
components of keys, OAEP and the one-step method, and PyCryptodome gives MGF1, OAEP and primes. The conditions on keys are
evaluated on Python's integers, on short keys and next to each bound. Factors need not be prime where the primality
test is a list."""
import hashlib, hmac, math, random, sys
from decimal import Decimal, getcontext
from Crypto.Cipher import PKCS1_OAEP
from Crypto.Hash import SHA1, SHA256, SHA512
from Crypto.PublicKey import RSA
from Crypto.Signature.pss import MGF1
from Crypto.Util.number import getPrime, isPrime
from cryptography.hazmat.primitives import hashes
from cryptography.hazmat.primitives.asymmetric import padding, rsa
from cryptography.hazmat.primitives.kdf.concatkdf import ConcatKDFHash

rng = random.Random(int(sys.argv[1]))  # the Mersenne Twister
getcontext().prec = 60
x = lambda b: "fail" if b is None else "x" + b.hex()
nums = lambda *v: " ".join(map(str, v))
size = lambda n: (n.bit_length() + 7) // 8
octets = lambda v, n: v.to_bytes(size(n), "big")
lcm = lambda p, q: math.lcm(p - 1, q - 1)
inverse = lambda a, n: pow(a, -1, n) if n > 1 and math.gcd(a, n) == 1 else None
xor = lambda a, b: bytes(c ^ d for c, d in zip(a, b))
FORMATS = ["basic", "prime-factor", "crt"]

def E(n):
    L, cbrt = n * Decimal(2).ln(), lambda v: (v.ln() / 3).exp()
    return (Decimal("1.923") * cbrt(L) * cbrt(L.ln() ** 2) - Decimal("4.69")) / Decimal(2).ln()
estimate = lambda n: 8 * round(E(n) / 8)
adequate = lambda s, n: 112 <= s <= 256 and s <= estimate(n)
in_range = lambda e: e % 2 == 1 and 65537 <= e < 2**256

def factors(k, e, prime=False):
    """Odd numbers p and q of k bits that meet the criteria, but for the size of e, with d."""
    while True:
        p, q = (getPrime(k, rng.randbytes) if prime else rng.getrandbits(k) | 1 for _ in "pq")
        if math.gcd(p, q) == 1 and (d := inverse(e, lcm(p, q))) and numbers(2 * k, e, d, p, q):
            return p, q, d

def numbers(n, e, d, p, q):
    return all(2 ** (n - 1) < r * r < 2**n and math.gcd(r - 1, e) == 1 for r in (p, q)) and \
        abs(p - q) * 2**100 > 2 ** (n // 2) and 2 ** (n // 2) < d < lcm(p, q) and d * e % lcm(p, q) == 1

def components(e, p, q, d):
    """The three formats."""
    return [[p * q, d], [p, q, d], [p * q, e, d, p, q, d % (p - 1), d % (q - 1), pow(q, -1, p)]]

def crt_holds(e, K):
    _, _, _, p, q, dP, dQ, qInv = K
    return 1 < dP < p - 1 and 1 < dQ < q - 1 and 1 < qInv < p and \
        dP * e % (p - 1) == 1 and dQ * e % (q - 1) == 1 and qInv * q % p == 1

def conversions():
    v, n, S = rng.getrandbits(rng.randrange(40)), rng.randrange(6), rng.randbytes(rng.randrange(5))
    print(f"len {v} => {max(v.bit_length(), 1)} {max(size(v), 1)}\nBS2I {x(S)} =>", int.from_bytes(S, "big") if S else "fail fail")
    print(f"I2BS {v} {n} =>", x(v.to_bytes(n, "big")) if v < 256**n else "fail fail")
    print(f"I2BS {256**n} {n} => fail fail\nI2BS {256**n - 1} {n} => x{'ff' * n}")
    a, n = rng.randrange(60), rng.randrange(30)
    print(f"inv {a} {n} => {inverse(a, n) or 'fail'}")
    n = rng.choice([rng.randrange(1, 30), rng.randrange(1900, 2100), rng.randrange(1, 20000)])
    print(f"E {n} => {round(E(n) * 10**9)} {estimate(n)}\nES {n} => {estimate(n)} {int(n % 2 == 0 and n >= 2048)}")
    print(f"cbrt {n} => {round((Decimal(n).ln() / 3).exp() * 10**9)}")
    for s in 111, 112, 256, 257, max(estimate(n), 0), max(estimate(n), 0) + 1:
        print(f"adequate {s} {n} => {int(adequate(s, n))}\nadequate {s} 20000 => {int(112 <= s <= 256)}")

def iteration(n, t, r, g):
    """The last value before 1 in the sequence of squares, unless it is n - 1."""
    y = [pow(g, r << j, n) for j in range(max(t, 1) + 1)]
    i = y.index(1) if 1 in y and n > 1 else 0
    return y[i - 1] if i and n - 1 not in y[:i] else None

def recovery():
    e = rng.choice([3, 5, 7, 17])
    p, q, d = factors(rng.randrange(11, 14), e, True)
    n, big, small = p * q, max(p, q), min(p, q)
    print(f"recover {n} {e} {d} fail => {big} {small}")
    for _ in range(6):  # other inputs, on which C.2 may refuse
        m, f, c = rng.choice([(n, e, d + rng.randrange(4)), (rng.randrange(1, 40), rng.randrange(1, 9), rng.randrange(1, 30))])
        a = (c * f - 1) * math.gcd(m - 1, c * f - 1)
        b, rest = divmod(m - a % m, a // m + 1)
        root = math.isqrt(max((b + 1) ** 2 - 4 * m, 0))
        good = not rest and root and root**2 == (b + 1) ** 2 - 4 * m
        print(f"recover {m} {f} {c} fail =>", nums((b + 1 + root) // 2, (b + 1 - root) // 2) if good else "fail")
        g = [rng.randrange(m) for _ in range(3)]
        t = ((c * f - 1) & -(c * f - 1)).bit_length() - 1
        y = next((y for v in g if (y := iteration(m, t, c * f - 1 >> t, v))), None) if t > 0 else None
        print(f"recover {m} {f} {c} 4 0 {nums(*g)} =>", nums(math.gcd(y - 1, m), m // math.gcd(y - 1, m)) if y else "fail")
        t, r = rng.randrange(5), rng.randrange(9)
        print(f"iteration {m} {t} {r} {g[0]} => {iteration(m, t, r, g[0]) or 'fail'}")
    t = ((d * e - 1) & -(d * e - 1)).bit_length() - 1
    g = next(g for g in range(n) if iteration(n, t, d * e - 1 >> t, g))
    p = math.gcd(iteration(n, t, d * e - 1 >> t, g) - 1, n)
    print(f"recover {n} {e} {d} 101 {'1 ' * 100}{g} => {p} {n // p}\nrecover {n} {e} {d} 102 {'1 ' * 101}{g} => fail")
    print(f"recover {n} {e} {d} 3 1 {g} 1 => {p} {n // p}\nrecover {n} {e} {d} 2 {g} 1 => fail")

def near(k, e):
    """Tuples (e, d, p, q) that meet the criteria for 2k bits or miss one of them narrowly."""
    p, q, d = factors(k, e)
    root, gap = math.isqrt(2 ** (2 * k - 1)), 2**k >> 100
    pairs = [(p, q), (p, p), (p, p + 2), (p, p + gap), (p, p + gap + 1), (p, p + gap + 2), (p, p + gap // 2 + 2), (p + 2 * gap, p)]
    for r in root - 1, root, root + 1, root + 2, 2**k - 2, 2**k - 1, 2**k, 2**k + 1, 2 ** (k - 1) + 1, p - (p - 1) % e:
        pairs += [(r, s) for s in range(q, q + 8, 2)] + [(s, r) for s in range(q, q + 8, 2)]
    for a, b in pairs:
        yield e, inverse(e, lcm(a, b)) or d, a, b
    for c in d - 1, d + 1, d + lcm(p, q), d + 2:
        yield e, c, p, q
    for a, b in (p, q), (p - 1, q - 1):  # e is made to fit d
        for c in 2**k - 1, 2**k, 2**k + 1, 2**k + 3, 2 ** (k - 1) + 1, lcm(a, b) - 1, 2 * a - 1, 2 * b - 1, 4 * a - 3, 4 * b - 3:
            if f := inverse(c, l := lcm(a, b)):
                yield from ((f + l * (t - 65537 // -l), c, a, b) for t in (0, 1))

def conditions(turn):
    k = rng.choice([rng.randrange(9, 30), rng.randrange(99, 106)])
    for e, d, p, q in near(k, rng.choice([65537, rng.getrandbits(40) | 1 + 2**39])):
        good = numbers(2 * k, e, d, p, q)
        print(f"criteria {2 * k} {nums(e, d, p, q)} => {int(good and in_range(e))}")
        print(f"apart {2 * k} {p} {q} => {int(abs(p - q) * 2**100 > 2**k)}")
        print(f"checkFactors fail 2 {p} {q} {2 * k} {nums(e, d, p, q)} => {int(good)}")
        if good:
            print(*(f"checkFactors fail 1 {r} {2 * k} {nums(e, d, p, q)} => 0" for r in (p, q)), sep="\n")
    for e in 65535, 65536, 65537, 65538, 65539, 2**256 - 1, 2**256, 2**256 + 1, 2**255 + 1, 1:
        print(f"inRange {e} => {int(in_range(e))}")
    for n in range(4):
        v = rng.getrandbits(n)
        print(f"checkLength {n} {v} => {int(n == 2 and v > 1)}\ncheckLength {k} {2**k - 1} => {1 - k % 2}")
    # Small primes, since primality is decided from the definition.
    k, e = 5 + turn % 8, 65537
    p, q, d = factors(k, e, True)
    keys = components(e, p, q, d)
    valid = lambda n, e, d, p, q: n == p * q and isPrime(p) and isPrime(q) and n.bit_length() % 2 == 0 and in_range(e) \
        and numbers(n.bit_length(), e, d, p, q)
    for a, b in (p, q), (q, p), (p, p), factors(k, e)[:2], (factors(k, e)[0], q), (p, factors(k, e)[1]), (2, 3), (3, 5), (7, 11):
        c = inverse(e, lcm(a, b)) or 1
        for n in a * b, a * b + 2, a + b:
            print(f"Valid {nums(n, e, c, a, b)} => {int(valid(n, e, c, a, b))}")
    for i, K in enumerate(keys):
        print(f"KeyPair {p * q} {e} {p} {q} {i} {nums(*K)} => 1\nKeyPair {p * q} {e} {q} {p} {i} {nums(*K)} => {int(i == 0)}")
        print(f"KeyPair {p * q} {e + 2} {p} {q} {i} {nums(*K)} => 0")
        for j in range(len(K)):
            for change in 1, p - 1, p, q - 1, lcm(p, q):
                print(f"KeyPair {p * q} {e} {p} {q} {i} {nums(*K[:j], K[j] + change, *K[j + 1:])} => 0")

def formats():
    """The steps that depend on the format, on short keys."""
    k = rng.randrange(9, 15)
    p, q, d = factors(k, rng.choice([3, 5, 7]), True)
    e = pow(d, -1, lcm(p, q))
    test, keys = f"fail 2 {p} {q}", components(e, p, q, d)
    tail = lambda i: " fail" * (i == 0)
    for i, K in enumerate(keys):
        head = lambda bits=2 * k, n=p * q: f"check-{FORMATS[i]} {test} {bits}{f' {e}' * (i == 2)} {n} {e}"
        print(f"{head()} {nums(*K)}{tail(i)} => 1\n{head(2 * k + 2)} {nums(*K)}{tail(i)} => 0\n{head(n=p * q + 2)} {nums(*K)}{tail(i)} => 0")
        print(f"{head(2 * k + 1)} {nums(*K)}{tail(i)} => 0\n{head(n=p * q + 2)} {nums(K[0] + 2, *K[1:])}{tail(i)} => 0")
        print(f"check-{FORMATS[i]} fail 1 {p} {2 * k}{f' {e}' * (i == 2)} {p * q} {e} {nums(*K)}{tail(i)} => 0")
        for j in range(len(K)):
            for change in 1, 2, p - 1, p, q - 1, q:
                print(f"{head()} {nums(*K[:j], K[j] + change, *K[j + 1:])}{tail(i)} => {int(i == 2 and j == 1)}")
    # Step 7 with another exponent, for which a component is 1 or next to its upper bound.
    K, g = keys[2], math.gcd(p - 1, q - 1)
    for a, b in (1, 1), (1, 1 + g), (1 + g, 1), (p - 2, q - 2), (p - 2, g - 1), (g - 1, q - 2), (1 + g, 1 + g), (p, 1 + g), (1 + g, q):
        if inverse(a, p - 1) and inverse(b, q - 1):
            f = next(f for f in range(pow(a, -1, p - 1), p * q, p - 1) if f * b % (q - 1) == 1)
            C = K[:5] + [a, b, K[7]]
            print(f"check-crt {test} {2 * k} {f} {p * q} {e} {nums(*C)} => {int(crt_holds(f, C))}")
    # q = p + 1 meets the other conditions if the test passes it.
    for a in range(p, p + 40):
        for b in a + 1, a - 1:
            if (c := inverse(65537, lcm(a, b))) and numbers(2 * k, 65537, c, a, b):
                C = components(65537, a, b, c)[2]
                print(f"check-crt fail 2 {a} {b} {2 * k} 65537 {a * b} 65537 {nums(*C)} => {int(crt_holds(65537, C))}")
        for u, v in (a, q), (q, a):  # a component is 2 for the even factor a
            if a % 2 == 0 and math.gcd(a, q) == math.gcd(a - 1, q - 1) == 1 and (c := inverse(65537, lcm(a, q))) and numbers(2 * k, 65537, c, a, q):
                f = next(f for f in range(a // 2, a * q, a - 1) if f % (q - 1) == q - 2)
                C = components(65537, u, v, c)[2][:5] + [pow(f, -1, u - 1), pow(f, -1, v - 1), pow(v, -1, u)]
                print(f"check-crt fail 2 {a} {q} {2 * k} {f} {a * q} 65537 {nums(*C)} => {int(crt_holds(f, C))}")
    # A product with one bit too few.
    a = math.isqrt(2 ** (2 * k - 1))
    print(f"check-prime-factor fail 0 {2 * k} {a * a} {e} {a} {a} {d} => 0")

def families(turn):
    """The nine methods of validation and the six generators, with factors that only a list calls prime."""
    bits = [2048, 1966, 1964, 3072][turn % 4]
    e = [65537, 2**256 - 189, 2**256 + 297, 65521, 2**255 + 95, 2**17 - 1, 2**17 + 29, 2**257 + 155][turn]
    p, q, d = factors(bits // 2, e)
    keys, test, n = components(e, p, q, d), f"fail 2 {p} {q}", p * q
    for i, K in enumerate(keys):
        tail, name = " fail" * (i == 0), FORMATS[i]
        for s, f, l, C in [(112, e, e.bit_length(), K), (estimate(bits) + 1, e, e.bit_length(), K), (112, e + 2, e.bit_length() + 1, K),
                           (112, e - 2, e.bit_length() - 1, K), (112, e, e.bit_length(), [K[0] + 2] + K[1:]),
                           *[(112, e, e.bit_length(), K[:1] + [e + c] + K[2:]) for c in (2, -2) if i == 2]]:
            ok, same = adequate(s, bits) and C[0] == K[0], C == K
            print(f"rsakpv1-{name} {test} {s} {bits} {f} {n} {e} {nums(*C)}{tail} => {int(ok and same and in_range(e) and f == e)}")
            print(f"rsakpv2-{name} {test} {s} {bits} {l} {n} {e} {nums(*C)}{tail} => "
                  f"{int(ok and same and 17 <= l <= 256 and l == e.bit_length())}")
            print(f"pkv-{name} {test} {s} {bits} {n} {e} {nums(*C)}{tail} => {int(ok and in_range(e))}")
    f = next(f for f in range(65539, 2**17, 2) if inverse(f, lcm(p, q)))
    print(f"rsakpv1-crt {test} 112 {bits} {f} {n} {e} {nums(*keys[2][:5], pow(f, -1, p - 1), pow(f, -1, q - 1), keys[2][7])} => 0")
    for l in range(4):
        print(*(f"exponent {l} {v} => {int(v % 2 and 2**l < 2 * v - 1 and v < 2**l)}" for v in range(28)), sep="\n")
    for v in (2 ** (turn + 4) + c for c in (-1, 1, 3)):
        print(f"exponent {turn + 4} {v} => {int(v < 2 ** (turn + 4))}\nexponent {turn + 5} {v} => {int(v > 2 ** (turn + 4))}")
    # An even exponent meets the other conditions if the factors are even.
    while not ((c := inverse(2**17, lcm(a := rng.getrandbits(1023) * 2, b := rng.getrandbits(1023) * 2 + 1 - turn % 2)))
               and numbers(2048, 2**17, c, a, b)):
        turn = 1
    print(f"rsakpv2-basic fail 2 {a} {b} 112 2048 18 {a * b} {2**17} {a * b} {c} fail => 0")
    print(f"rsakpv2-prime-factor fail 2 {a} {b} 112 2048 18 {a * b} {2**17} {a} {b} {c} => 0")
    # The generators do not look at the lengths of the factors.
    small, edge = factors(40, e, True), lambda d: f"{e * d} 2"  # the second makes d the private exponent
    while turn < 6 and not (d < 2**1040 and d > 2**1024):
        p, q, d = factors(520, e, True)
    n, m, l = p * q, rng.randrange(3, 99, 2), e.bit_length()
    for i, K in enumerate(components(e, p, q, d)):
        passes = pow(m, e * d, n) == m
        for s, bits in (112, 2048), (113, 2048), (112, 2047):
            result = lambda ok: "fail fail" if bits % 2 else nums(n, e, *K) if ok and passes and s == 112 else "fail"
            head = f"rsakpg1-{FORMATS[i]} {s} {bits} {e} {m}"
            print(f"{head} 3 {edge(2**1024)} {p} {q} fail => {result(in_range(e))}\n{head} 3 {edge(2**1024 + 1)} {p} {q} fail => {result(False)}")
            print(f"{head} 2 {p} {q} fail => {result(in_range(e))}\n{head} 4 {f'{small[0]} {small[1]} ' * 2}{p} {q} fail => {result(in_range(e))}")
            print(f"{head} 2 fail {p} {q} => {result(False)}\n{head} 2 {e + 1} {q} {p} {q} => {result(False)}")
            if e.bit_length() == l and e % 2:
                head, ok, f = f"rsakpg2-{FORMATS[i]} {s} {bits} {l} {m}", 17 <= l <= 256, 2**l - 1
                print(f"{head} 1 {e} 3 {e} {edge(2**1024)} {e} {p} {q} fail => {result(ok)}")
                print(f"{head} 1 {e} 3 {e} {edge(2**1024 + 1)} {e} {p} {q} fail => {result(False)}")
                print(f"{head} 1 {e} 2 {e} {p} {q} fail => {result(ok)}\n{head} 2 fail {e} 1 {e} {p} {q} => {result(False)}")
                print(f"{head} 4 {f} {e} {e} fail 4 {f} {f + 1} {q} {e} {small[0]} {small[1]} {e} {p} {q} fail => {result(ok)}")
                print(f"{head} 1 {e} 2 fail {e} {p} {q} => {result(False)}")
                print(*(f"{head} 1 {e} {c + 2} {f'{e} {e + 1} {q} ' * c}{e} {p} {q} fail => {result(ok)}" for c in (1, 2)), sep="\n")

def mgf(h, seed, n):
    return MGF1(seed, n, h)

def encode(g, seed, DB, Y=0):
    masked = xor(DB, mgf(g, seed, len(DB)))
    return bytes([Y]) + xor(seed, mgf(g, masked, len(seed))) + masked

def operations(turn):
    e = 65537
    p, q, d = factors([1024, 1028, 1021][turn] if turn < 3 else rng.randrange(9, 40), e, True)
    key = turn < 3 and rsa.RSAPrivateNumbers(p, q, d, rsa.rsa_crt_dmp1(d, p), rsa.rsa_crt_dmq1(d, q), rsa.rsa_crt_iqmp(p, q),
                                             rsa.RSAPublicNumbers(e, p * q))
    n, keys = p * q, [f"{i} {nums(*K)}" for i, K in enumerate(components(e, p, q, d))]
    k, public = size(n), f"{n} {e}"
    for K in keys:
        for c in 0, 1, 2, n - 2, n - 1, n, n + 2, p, q, rng.randrange(n):
            print(f"RSADP {K} {c} =>", pow(c, d, n) if 1 < c < n - 1 else "fail")
        c = rng.randrange(2, n - 1)
        for C in octets(c, n), b"\0" + octets(c, n), octets(c, n)[1:], octets(n - 1, n), b"":
            print(f"RECOVER {K} {x(C)} => {x(octets(pow(c, d, n), n) if C == octets(c, n) else None)}")
    for m in 0, 1, 2, n - 2, n - 1, n, rng.randrange(n):
        print(f"RSAEP {public} {m} =>", pow(m, e, n) if 1 < m < n - 1 else "fail")
        print(f"consistent {public} {d} {m} =>", 1 if 1 < m < n - 1 else "fail fail")
        print(f"consistent {public} {d + 1} {m} =>", int(pow(m, e * (d + 1), n) == m) if 1 < m < n - 1 else "fail fail")
        for c, status in (d, 0), (d, 1), (d + 1, 0), (d + 1, 1):
            print(f"revalidate {public} {c} {m} {status} =>", int(pow(m, e * c, n) == m) & status if 1 < m < n - 1 else "fail fail")
    for z in 2, n - 2, rng.randrange(2, n - 1):
        pair = f"{x(octets(z, n))} {x(octets(pow(z, e, n), n))}"
        print(f"GENERATE {public} 5 {' '.join(x(octets(v, n)) for v in (0, 1, n - 1, z))} fail => {pair}")
        print(f"GENERATE {public} 2 {x(octets(z, n))} fail => {pair}\nGENERATE {public} 3 {x(octets(1, n))} fail {x(octets(z, n))} => fail")
    # Key agreement, with a second key of another length.
    P, Q, D = factors(rng.randrange(9, 40), e, True)
    N, other = P * Q, f"1 {P} {Q} {D}"
    zU, zV, nonce = rng.randrange(2, n - 1), rng.randrange(2, N - 1), rng.randbytes(5)
    ZU, ZV, CU, CV = octets(zU, n), octets(zV, N), octets(pow(zU, e, n), n), octets(pow(zV, e, N), N)
    kdf = lambda Z, b=CV: ConcatKDFHash(hashes.SHA256(), 20, b"\1" + CU + b"\3" + b + b"\2").derive(Z)
    method, refusing, K = "x03 2 160 x01 x02 2 0 0", "x 0 1 0", rng.choice(keys)
    print(f"KAS1-U {public} 1 {x(ZU)} {x(nonce)} {method} => {x(CU)} {x(kdf(ZU, nonce))}\nKAS1-V {K} {x(CU)} {x(nonce)} {method} => {x(kdf(ZU, nonce))}")
    print(f"KAS2-U {other} {public} 1 {x(ZU)} {x(CV)} {method} => {x(CU)} {x(kdf(ZU + ZV))}")
    print(f"KAS2-V {K} {N} {e} 1 {x(ZV)} {x(CU)} {method} => {x(CV)} {x(kdf(ZU + ZV))}")
    for line in (f"KAS1-U {public} 1 {x(ZU)} fail {method}", f"KAS1-U {public} 1 fail {x(nonce)} {method}",
                 f"KAS1-U {public} 1 {x(ZU)} {x(nonce)} {refusing}", f"KAS2-U {other} {public} 1 {x(ZU)} fail {method}",
                 f"KAS2-U {other} {public} 1 fail {x(CV)} {method}", f"KAS2-U {other} {public} 1 {x(ZU)} x {method}",
                 f"KAS2-U {other} {public} 1 {x(ZU)} {x(CV)} {refusing}", f"KAS2-V {K} {N} {e} 1 {x(ZV)} x {method}",
                 f"KAS2-V {K} {N} {e} 1 fail {x(CU)} {method}", f"KAS2-V {K} {N} {e} 1 {x(ZV)} {x(CU)} {refusing}"):
        print(line, "=> fail fail")
    print(f"KAS1-V {K} x {x(nonce)} {method} => fail\nKAS1-V {K} {x(CU)} {x(nonce)} {refusing} => fail")
    if not key:
        return
    private = key.private_key()
    print(f"recover {n} {e} {d} fail => {nums(*rsa.rsa_recover_prime_factors(n, e, d))}")
    print(f"pkv-crt 1 112 {n.bit_length()} {public} {public} {nums(d, p, q, key.dmp1, key.dmq1, key.iqmp)} => 1")
    for L in k // 2 - 1, k // 2, k // 2 + 1:  # long outputs, and additional input next to the limit
        DB = hashlib.shake_128(b"").digest(L) + bytes(max(k - 2 * L - 2, 0)) + b"\1"
        C = octets(pow(int.from_bytes(encode(SHA1, rng.randbytes(L), DB[:k - L - 1]), "big"), e, n), n)
        print(f"DECRYPT 11 {L} 999 0 {keys[0]} {x(C)} x =>", "x" if 2 * L + 1 < k else "fail" if 2 * L < k else "fail fail")
    for A in bytes(8), bytes(9):
        DB = hashlib.shake_128(A).digest(4) + bytes(k - 10) + b"\1"
        C = octets(pow(int.from_bytes(encode(SHA1, b"seed", DB), "big"), e, n), n)
        print(f"ENCRYPT 11 4 9 0 {public} x {x(A)} {x(b'seed')} =>", x(C) if len(A) < 9 else "fail fail")
        print(f"DECRYPT 11 4 9 0 {keys[0]} {x(C)} {x(A)} =>", "x" if len(A) < 9 else "fail fail")
    m = 2**2048 - int.from_bytes(encode(SHA1, rng.randbytes(20), SHA1.new().digest() + bytes(214) + b"\1"), "big")
    print(*(f"DECRYPT 0 0 0 {m} 2048 {x(octets(c, m))} x => x" for c in (2, m - 2)), sep="\n")
    print(f"DECRYPT 0 0 0 {2**2040 - 1} 3 x x => fail fail\nDECRYPT 0 0 0 {2**2040} 3 x x => fail")
    for (i, h, H), (j, g, G) in rng.sample([(a, b) for a in HASHES for b in HASHES], 3):
        L, A = h.digest_size, rng.randbytes(rng.randrange(9))
        for M in b"", rng.randbytes(rng.randrange(40)), rng.randbytes(k - 2 * L - 2), b"\1\0":
            C = private.public_key().encrypt(M, padding.OAEP(padding.MGF1(G), H, A or None))
            print(f"DECRYPT {i} {j} {rng.choice(keys)} {x(C)} {x(A)} => {x(M)}")
            seed = rng.randbytes(L)
            cipher = PKCS1_OAEP.new(RSA.construct((n, e, d)), h, lambda s, l: mgf(g, s, l), A, lambda _: seed)
            print(f"ENCRYPT {i} {j} {public} {x(M)} {x(A)} {x(seed)} => {x(cipher.encrypt(M))}")
        print(f"ENCRYPT {i} {j} {public} {x(bytes(k - 2 * L - 1))} {x(A)} {x(seed)} => fail\nENCRYPT {i} {j} {public} x x fail => fail")
        HA, rest = h.new(A).digest(), k - 2 * L - 1
        for Y, DB in [(1, HA + bytes(rest - 1) + b"\1"), (0, xor(HA, bytes(L - 1) + b"\1") + bytes(rest - 1) + b"\1"), (0, HA + bytes(rest)),
                      (0, HA + bytes(rest - 2) + b"\2\1"), (0, HA + bytes(rest - 1) + b"\x81"), (0, HA + bytes(rest - 2) + b"\0\1")]:
            C = octets(pow(int.from_bytes(encode(g, seed, DB, Y), "big"), e, n), n)
            try:
                M = cipher.decrypt(C)
            except ValueError:
                M = None
            print(f"DECRYPT {i} {j} {rng.choice(keys)} {x(C)} {x(A)} => {x(M)}")
        for D in b"\0" + C, C[1:], b"", octets(n - 1, n), octets(1, n), octets(n, n):
            print(f"DECRYPT {i} {j} {rng.choice(keys)} {x(D)} {x(A)} => fail")

HASHES = [(0, SHA1, hashes.SHA1()), (2, SHA256, hashes.SHA256()), (4, SHA512, hashes.SHA512())]

def masks():
    (i, h, _), seed = rng.choice(HASHES), rng.randbytes(rng.randrange(70))
    for n in 0, 1, h.digest_size, h.digest_size + 1, rng.randrange(300):
        print(f"MGF {i} {x(seed)} {n} => {x(mgf(h, seed, n))}")
    shake = lambda X: hashlib.shake_128(X).digest(3)
    for n in 4, 5, 6, 9, 10:  # messages of fewer than 10 bytes
        seed = rng.randbytes(n)
        print(f"MGF 11 3 10 {x(seed)} 5 => {x((shake(seed + bytes(4)) + shake(seed + bytes([0, 0, 0, 1])))[:5] if n < 6 else None)}")
        print(f"MGF 11 3 10 {x(seed)} 0 => {x(b'' if n < 10 else None)}")
    print(f"MGF 11 3 10 x {3 * 2**32 + 1} => fail\nMGF 11 3 10 x 999 => {x(b''.join(shake(c.to_bytes(4, 'big')) for c in range(333)))}")

def confirmation():
    bits = lambda X: "".join(f"{v:08b}" for v in X)
    some = lambda n: "".join(rng.choice("01") for _ in range(n))
    out = lambda s: x(int("1" + s + "0" * (-len(s) % 8), 2).to_bytes((len(s) + 15) // 8, "big")[1:])
    U, V, a, b = some(rng.randrange(1, 9)), some(rng.randrange(1, 9)), rng.randbytes(2), rng.randbytes(3)
    for t in None, "", some(rng.randrange(1, 9)):
        text = "fail" if t is None else "b" + t
        for i, kind in enumerate("1V 1V 1U 2V 2U 1v".split()):
            for u, v in (U, V), ("", V), (U, ""):  # only IDU may be null, and not in KAS2
                body = u + v + bits(a + b) if kind[1] == "U" else v + u + bits(b * (kind[1] == "V") + a)
                print(f"format {i} b{u} b{v} {x(a)} {x(b)} {text} =>", "fail fail" if not (v and (u or i in (0, 5))) else
                      out(bits(f"KC_{kind[0]}_{kind[1].upper()}".encode()) + body + (t or "")))
        print(f"MacData {x(b + b)} b{V} b{U} {x(a)} {x(b)} {text} => {out(bits(b + b) + V + U + bits(a + b) + (t or ''))}")
        print(f"MacData {x(b + b)} b b{V} {x(a)} {x(b)} {text} => fail fail")
    K, n = rng.randbytes(rng.randrange(14, 20)), 16
    tag = hmac.digest(K[:n], b"KC_1_V" + b + a + a, "sha256")[:8]
    check = f"2 128 64 5 {x(a)} {x(b)} {x(a)} x fail"
    print(f"KTS-confirm {n} {x(K)} 0 => {x(K if len(K) >= n else None)}\nKTS-confirm {len(K)} {x(K)} 0 => {x(K)}")
    print(f"KTS-confirm {n} {x(K)} 2 {check} => {x(tag if len(K) >= n else None)}")
    print(f"KTS-confirm {n} {x(K)} 3 {check} {x(tag)} => {x(K[n:] if len(K) >= n else None)}\nKTS-confirm {n} {x(K)} 3 {check} {x(tag[::-1])} => fail")

print("recover 15 3 1 1 2 => fail\nrecover 15 7 1 1 2 => fail\nrecover 9 3 1 fail => fail")
print(*(f"recover {n} {e} 2 fail => fail" for n, e in ((15, 8), (18, 10), (20, 12), (24, 15), (28, 18))), sep="\n")
for turn in range(int(sys.argv[2])):
    conversions(), recovery(), conditions(turn), formats(), operations(turn), masks(), confirmation()
    if turn < 8:
        families(turn)
