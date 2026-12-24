#!/usr/bin/env python3
"""Sp800108Second.py SEED COUNT: vectors on random inputs from the packages cryptography and PyCryptodome and, for
what they lack, from the loops of section 4 over the runner's small function, with strings as Python's strings."""
import random, sys
from cryptography.hazmat.primitives import hashes
from cryptography.hazmat.primitives.ciphers import algorithms
from cryptography.hazmat.primitives.kdf.kbkdf import KBKDFCMAC, KBKDFHMAC, CounterLocation, Mode
from Crypto.Hash import KMAC128, KMAC256
rng = random.Random(int(sys.argv[1]))
x = lambda s: "x" + s.hex()
bits = lambda n: "".join(rng.choice("01") for _ in range(n))
out = lambda s: x(bytes(int(s[i:i + 8].ljust(8, "0"), 2) for i in range(0, len(s), 8)))
HASHES = {"SHA-1": hashes.SHA1, "SHA2-224": hashes.SHA224, "SHA2-256": hashes.SHA256, "SHA2-384": hashes.SHA384,
          "SHA2-512": hashes.SHA512, "SHA2-512/224": hashes.SHA512_224, "SHA2-512/256": hashes.SHA512_256,
          "SHA3-224": hashes.SHA3_224, "SHA3-256": hashes.SHA3_256, "SHA3-384": hashes.SHA3_384, "SHA3-512": hashes.SHA3_512}

class Refused(Exception):
    pass

def small(h, key):
    def prf(s):
        if len(s) >= 200:
            raise Refused(4)
        return format(int("1" + key + s, 2) ** 2 % 1000003 % 2 ** h, f"0{h}b")
    return prf

def encode(weights, T):
    return "".join(str(T >> w & 1) for w in weights)

def kdf(prf, h, mode, r, fields, iv, L):
    """fields are strings, and 0 and 1 for the places of the chained value and of the counter."""
    n, result, K, A = -(-L // h), "", iv, "".join(f for f in fields if f not in (0, 1))
    if n > 2 ** (len(r) if mode == 1 else 32) - 1:
        raise Refused(1)
    for i in range(1, n + 1):
        A = prf(A) if mode == 3 else A
        K = prf("".join(["", K, A][mode - 1] if f == 0 else encode(r, i) if f == 1 else f for f in fields))
        result += K
    return result[:L]

def attempt(f):
    try:
        return out(f())
    except Refused as e:
        return f"fail {e}"

def weights(n):
    return rng.sample(range(n), n)

for _ in range(int(sys.argv[2])):
    label, context, r, t = rng.randbytes(rng.randrange(20)), rng.randbytes(rng.randrange(40)), rng.randint(1, 4), rng.randint(2, 4)
    n, (where, order) = rng.randint(1, 200), rng.choice([(CounterLocation.BeforeFixed, "000102030405"), (CounterLocation.AfterFixed, "000203040501")])
    name, key = rng.choice(list(HASHES)), rng.randbytes(rng.randrange(1, 200))
    K = KBKDFHMAC(HASHES[name](), Mode.CounterMode, n, r, t, where, label, context, None).derive(key)
    print(f"KDF-HMAC-{name} 1 {8 * r} x{order} {8 * t} {x(key)} {x(label)} {x(context)} x {8 * n} => {x(K)}")
    key = rng.randbytes(rng.choice([16, 24]))  # The package reads 32 bytes as a key of AES-256.
    for k in key, rng.randbytes(32):
        K = KBKDFCMAC(algorithms.AES, Mode.CounterMode, n, r, t, where, label, context, None).derive(k)
        print(f"KDF-CMAC-AES{8 * len(k)} 1 {8 * r} x{order} {8 * t} {x(k)} {x(label)} {x(context)} x {8 * n} => {x(K)}")
    print(f"KDF-CMAC-AES256 1 {8 * r} x{order} {8 * t} {x(key)} {x(label)} {x(context)} x {8 * n} => fail 4")
    for size, mac in ("128", KMAC128), ("256", KMAC256):
        key, n = rng.randbytes(rng.randrange(32, 200)), rng.randint(8, 200)
        for S in label, b"":
            K = mac.new(key=key, data=context, mac_len=n, custom=S).digest()
            print(f"KDF-KMAC-{size} {x(key)} {x(context)} {8 * n}{f' {x(S)}' * bool(S)} => {x(K)}")

    for mode in 1, 2, 3:
        h, key, label, context, iv = rng.choice([1, 5, 16]), bits(9), bits(rng.randrange(20)), bits(rng.randrange(20)), bits(rng.randrange(9))
        r, t, prf = weights(rng.randint(1, 5)), weights(rng.randint(3, 9)), small(h, key)
        most = h * (2 ** len(r) - 1)
        for L in 0, 1, h, h + 1, most, most + 1, most + h + 1, 2 ** len(t) - 1, 2 ** len(t), rng.randrange(100):
            order, counted = [0, 1] + rng.sample(range(2, 6), rng.randrange(5)), mode == 1 or rng.random() < .5
            rng.shuffle(order)
            long = context + bits(rng.choice([0, 0, 0, 150]))
            values = [0, 1, label, "0" * 8, long, encode(t, L)]
            K = "fail 3" if 5 in order and L >> len(t) else \
                attempt(lambda: kdf(prf, h, mode, r * counted, [values[f] for f in order], iv, L))
            print(f"KDF-small-{h} {mode} {x(bytes(r)) if counted else -1} {x(bytes(order))} {x(bytes(t))} b{key} b{label} b{long} b{iv} {L} => {K}")
            fixed = "".join(values[2:])
            K = "fail 3" if L >> len(t) else attempt(lambda: kdf(
                prf, h, mode, r, [0, 1, fixed, prf(fixed) if mode == 1 else ""], prf(fixed) if mode == 2 else "", L))
            print(f"guarded-small-{h} {mode} {x(bytes(r))} {x(bytes(t))} b{key} b{label} b{long} {L} => {K}")

    s, w, T = bits(rng.randrange(40)), weights(rng.randint(1, 12)), rng.getrandbits(14)
    print(f"turn b{s} => b" + "".join(s[i:i + 8][::-1] for i in range(0, len(s), 8)))
    print(f"digits {x(bytes(w))} {T} => b{encode(w, T)}")
    print(f"digits 14 {T} => b{T:014b}")
    a, b, c, d = sorted(rng.sample(range(41), 4))
    s = bits(40)
    print(f"keys b{s} {c} {d} {a} {b} {b} {c} => b{s[c:d]} b{s[a:b]} b{s[b:c]}")
    print(f"keys b{s} {a} {c} {c - 1} {d} => fail")
