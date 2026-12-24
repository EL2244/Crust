#!/usr/bin/env python3
"""Rfc9474Second.py SEED COUNT: encodings and signatures from pycryptodome's RSASSA-PSS, on moduli of several lengths,
and the blinding and the errors from Python's integers. The generator is Python's Mersenne Twister."""
import math, random, sys
from Crypto.Hash import SHA384
from Crypto.PublicKey import RSA
from Crypto.Signature import pss
from Crypto.Util.number import getPrime
rng = random.Random(int(sys.argv[1]))
x = lambda s: "x" + s.hex()
TOO_LONG, ENCODING, BLINDING, INPUT, SIGNING, RANGE, SIGNATURE, SIZE, RANDOMNESS = (f"fail {i}" for i in range(9))

def key(bits, e, p=None):
    """A modulus of this many bits, with the factor p if that is given."""
    while True:
        a = p or getPrime(bits // 2, rng.randbytes)
        b = getPrime(bits - a.bit_length() + rng.randrange(2), rng.randbytes)
        if (a * b).bit_length() == bits and a != b and math.gcd(e, (a - 1) * (b - 1)) == 1:
            return a * b, pow(e, -1, math.lcm(a - 1, b - 1)), a, b

def sign(n, e, d, p, q, salt, msg):
    """The library's own blinding fails now and then on a modulus with a small factor."""
    while True:
        try:
            K = RSA.construct((n, e, d, p, q), consistency_check=False)
            return pss.new(K, salt_bytes=len(salt), rand_func=lambda _: salt).sign(SHA384.new(msg))
        except ValueError:
            pass

print("keyAlgorithm => 1 2 840 113549 1 1 10")
for i in range(int(sys.argv[2])):
    a, b = rng.choice([0, 1, rng.getrandbits(70)]), rng.choice([1, 6, rng.getrandbits(70) + 1, 256**rng.randrange(9)])
    print(f"size {b} => {b.bit_length()} {(b.bit_length() + 7) // 8}\nbezout {a} {b} => {math.gcd(a, b)}")
    print(f"inverse {a} {b} => {pow(a, -1, b) if math.gcd(a, b) == 1 else 'fail'}")
    s, j, l = rng.randbytes(9), rng.randrange(11), rng.randrange(11)
    print(f"slice {x(s)} {j} {l} => {x(s[j:l + 1])}")
    print(f"residue {b} {x(s)} => {int.from_bytes(s) % b} {x((int.from_bytes(s) % b).to_bytes((b.bit_length() + 7) // 8))}")
    sLen, randomized = rng.choice([48, 0]), rng.randrange(2)
    V = x(f"RSABSSA-SHA384-PSS{'ZERO' * (not sLen)}-{'Randomized' if randomized else 'Deterministic'}".encode())
    bits, e = rng.choice([1024, 1025, 1026, 1031, 8 * (50 + sLen) - 6]), rng.choice([3, 17, 65537])
    # Every other key has the factor 5 or 11, so that messages and factors without an inverse occur.
    n, d, p, q = key(bits, e, rng.choice([5, 11]) if i % 2 else None)
    k, pk = (bits + 7) // 8, f"{n} {e}"
    prefix, msg, salt = rng.randbytes(32), rng.randbytes(rng.choice([0, 1, 31, 32, 200])), rng.randbytes(sLen)
    prepared = prefix * randomized + msg
    sig = sign(n, e, d, p, q, salt, prepared)
    m, r = pow(int.from_bytes(sig), e, n), rng.choice([1, n - 1, rng.randrange(1, n), p * rng.randrange(1, q)])
    print(f"prepare {V} {x(msg)} {x(prefix * randomized)} => {x(prepared)}\nmessage {V} {x(prepared)} => {x(msg)}")
    print(f"message {V} {x(prefix[:31])} => {'fail' if randomized else x(prefix[:31])}")
    print(f"encode {V} {bits - 1} {x(prepared)} {x(salt)} => {x(m.to_bytes((bits + 6) // 8))}")
    print(f"encode {V} {8 * (49 + sLen)} {x(prepared)} fail => {ENCODING}")
    print(f"encode {V} {8 * (49 + sLen) + 1} {x(prepared)} fail => {RANDOMNESS}")
    print(f"accept {V} {pk} {x(prepared)} {x(sig)} => {x(msg)}\naccept {V} {pk} {x(prepared)}00 {x(sig)} => fail")
    print(f"blind {V} {2**(8 * (49 + sLen)) + 1} {e} {x(prepared)} {x(salt)} 1 => {ENCODING}")
    print(f"blind {V} {pk} {x(prepared)} {x(salt)} fail => {RANDOMNESS if math.gcd(m, n) == 1 else INPUT}")
    print(f"blindSign {pk} {n} {d} {x(n.to_bytes(k))} => {RANGE}\nblindSign {pk} {n} {d} {x((n - 1).to_bytes(k))} => {x((n - 1).to_bytes(k))}")
    print(f"blindSign {pk} {n} {d} x => {x(bytes(k))}\nblindSign {pk} {n} {d} x{'00' * k}01 => {x((1).to_bytes(k))}")
    print(f"blindSign {pk} {n} {d + 1} x02 => {SIGNING}\nblindSign {pk} {n + 2} 1 {x(n.to_bytes(k))} => {SIGNING}")
    if randomized:
        print(f"protocol {V} {pk} {d} {x(msg)} fail {x(salt)} {r} => {RANDOMNESS}")
    if error := INPUT if math.gcd(m, n) > 1 else BLINDING if math.gcd(r, n) > 1 else None:
        print(f"blind {V} {pk} {x(prepared)} {x(salt)} {r} => {error}")
        print(f"protocol {V} {pk} {d} {x(msg)} {x(prefix)} {x(salt)} {r} => {error}")
        continue
    inv, z = pow(r, -1, n), m * pow(r, e, n) % n
    s = pow(z, d, n)
    print(f"blind {V} {pk} {x(prepared)} {x(salt)} {r} => {x(z.to_bytes(k))} {inv}")
    print(f"blindSign {pk} {p} {q} {d % (p - 1)} {d % (q - 1)} {pow(q, -1, p)} {x(z.to_bytes(k))} => {x(s.to_bytes(k))}")
    print(f"protocol {V} {pk} {d} {x(msg)} {x(prefix)} {x(salt)} {r} => {x(prepared)} {x(sig)}")
    for t, u, out in ((s.to_bytes(k), inv, x(sig)), (s.to_bytes(k), inv - n, x(sig)), (s.to_bytes(k), inv + 1, SIGNATURE),
                      (s.to_bytes(k + 1), inv, SIZE), (s.to_bytes(k)[1:], inv, SIZE), ((s ^ 1).to_bytes(k), inv, SIGNATURE)):
        print(f"finalize {V} {pk} {x(prepared)} {x(t)} {u} => {out}")
    if s + n < 256**k:
        print(f"finalize {V} {pk} {x(prepared)} {x((s + n).to_bytes(k))} {inv} => {x(sig)}")
