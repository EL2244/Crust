#!/usr/bin/env python3
"""Rfc7748.py SEED COUNT: X25519 and X448 on random inputs from the package cryptography, encodings from Python's
integers and, if cypari is installed, the ladder on small fields and Appendix A from PARI."""
import random, sys
from cryptography.hazmat.primitives.asymmetric import x25519, x448
try:
    from cypari import pari
except ImportError:
    pari = None
rng = random.Random(int(sys.argv[1]))
x = lambda s: "x" + s.hex()
p, q = 2**255 - 19, 2**448 - 2**224 - 1

def suitable(p, h, t, A):
    if A <= 2 or (A - 2) % 4 or (A * A - 4) % p == 0:
        return False
    n = int(pari(f"ellcard(ellinit([0,{A},0,1,0],{p}))"))
    return all(m % c == 0 and pari(f"isprime({m // c})") for m, c in ((n, h), (2 * p + 2 - n, t)))

def appendix():
    p = rng.choice([int(r) for r in pari("primes([5, 120])")])
    A, k = rng.randrange(p), rng.randrange(4 * p)
    for h, t in ((8, 4), (4, 8), (4, 4), (4, 12)):
        for a in {A, *(a for a in range(p) if suitable(p, h, t, a))}:
            print(f"Suitable {p} {h} {t} {a} => b{int(suitable(p, h, t, a))}")
    name, h = ("find1Mod4", 8) if p % 4 == 1 else ("find3Mod4", 4)
    print(f"{name} {p} =>", next((a for a in range(p) if suitable(p, h, 4, a)), "fail"))
    if (A * A - 4) % p:
        pari(f"E=ellinit([0,{A},0,1,0],{p})")
        n = int(pari("ellcard(E)"))
        print(f"orders {p} {A} => {n} {2 * p + 2 - n} {pari('ellap(E)')}")
        points = [(u, int(v)) for u in range(1, p) for v in pari(f"lift(ellordinate(E,{u}))")]
        for order in [*map(int, pari(f"divisors({n})")), n + 1]:
            print(f"findBasepoint {p} {A} {order} =>",
                  next((u for u, v in points if order % int(pari(f"ellorder(E,[{u},{v}])")) == 0), "fail"))
        u, v = rng.choice(points)
        R, bits = pari(f"lift(ellmul(E,[{u},{v}],{k}))"), max(k.bit_length(), p.bit_length())
        print(f"ladder {p} {bits} {(A - 2) * pow(4, -1, p) % p} {k} {u} => {R[0] if len(R) == 2 else 0}")

def boundaries():
    """Small cases in full. Each A comes with the cofactors that its curve and twist have, or its singular cubic."""
    for n in range(13):
        print(f"Requirement1 7 {n} => b{int(n not in (7, 8))}")
        for h in range(5):
            print(f"HasCofactor {n} {h} => b{int(h > 0 and n % h == 0 and bool(pari(f'isprime({n // h})')))}")
    for p in (5, 11, 13, 17):
        for A in range(p):
            n = 1 + sum((v * v - u**3 - A * u * u - u) % p == 0 for u in range(p) for v in range(p))
            h, t = (m // int(pari(f"vecmax(factor({m})[,1])")) for m in (n, 2 * p + 2 - n))
            print(f"Suitable {p} {h} {t} {A} => b{int(A % 4 == 2 and (A * A - 4) % p != 0)}")

print("X25519-keys fail => fail\nX448-keys fail => fail")
if pari:
    boundaries()
for _ in range(int(sys.argv[2])):
    for name, n, r, private, public in (("X25519", 32, p, x25519.X25519PrivateKey, x25519.X25519PublicKey),
                                        ("X448", 56, q, x448.X448PrivateKey, x448.X448PublicKey)):
        k = rng.randbytes(n)
        u = rng.choice([rng.randbytes(n), (r + rng.randrange(2, 19)).to_bytes(n, "little")])
        key = private.from_private_bytes(k)
        K = key.exchange(public.from_public_bytes(u))
        print(f"{name} {x(k)} {x(u)} => {x(K)}\n{name}-shared {x(k)} {x(u)} => {x(K)}")
        print(f"{name}-public {x(k)} => {x(key.public_key().public_bytes_raw())}")
        print(f"{name}-keys {x(k)} => {x(k)} {x(key.public_key().public_bytes_raw())}")
        bits, s = r.bit_length(), int.from_bytes(u, "little")
        print(f"decodeUCoordinate {bits} {x(u)} => {s % 2**bits % r} {s}")
        s = int.from_bytes(k, "little")
        print(f"{name}-scalar {x(k)} =>", 2**254 + s % 2**254 // 8 * 8 if n == 32 else 2**447 + s % 2**447 // 4 * 4)
    bits = rng.randrange(40)
    swap, v, w = rng.randrange(2), rng.getrandbits(bits), rng.getrandbits(bits)
    print(f"cswap {bits} {swap} {v} {w} => {swap * (2**bits - 1)}", *[v, w][::1 - 2 * swap])
    if pari:
        appendix()
