#!/usr/bin/env python3
"""Rfc9474.py SEED COUNT: signatures from PyCryptodome, blinded with Python's integers, and each refusal."""
import math, random, sys
from Crypto.Hash import SHA384
from Crypto.PublicKey import RSA
from Crypto.Signature import pss
from Crypto.Util.number import getPrime
rng = random.Random(int(sys.argv[1]))
x = lambda s: "x" + s.hex()

def key(bits):
    while True:
        p, q, e = getPrime(bits // 2 + 1, rng.randbytes), getPrime(bits - bits // 2 - 1, rng.randbytes), rng.choice([3, 65537])
        if (p * q).bit_length() == bits and math.gcd(e, (p - 1) * (q - 1)) == 1:
            return p * q, e, pow(e, -1, math.lcm(p - 1, q - 1)), p

print("slice x010203040506 1 5 => x0203040506\nnumbers 0 1 => 1 0 1\nnumbers 1 1 => 1 0 1")
for i in range(int(sys.argv[2])):
    name, sLen = rng.choice([("PSS", 48), ("PSSZERO", 0)])
    name, prefix = rng.choice([(name + "-Randomized", rng.randbytes(32)), (name + "-Deterministic", b"")])
    least = 8 * (48 + sLen) + 10
    bits = least + i % 9
    n, e, d, p = key(bits)
    k = (bits + 7) // 8
    o = lambda v: x(v.to_bytes(k, "big"))
    msg, salt, r = rng.randbytes(rng.choice([0, 1, 40])), rng.randbytes(sLen), rng.choice([1, n - 1, rng.randrange(1, n)])
    M = prefix + msg
    sig = pss.new(RSA.construct((n, e, d)), rand_func=lambda _: salt, salt_bytes=sLen).sign(SHA384.new(M))
    s, inv = int.from_bytes(sig, "big"), pow(r, -1, n)
    m = pow(s, e, n)
    z, blind_sig = m * pow(r, e, n) % n, s * r % n
    print(f"protocol-{name} {n} {e} {x(msg)} {x(prefix) if prefix else 'fail'} {x(salt)} {r} {n} {d} => {x(M)} {x(sig)}")
    print(f"protocol-{name} {n} {e} {x(msg)} fail {x(salt)} {r} {n} {d} => {'fail' if prefix else x(M) + ' ' + x(sig)}")
    print(f"message-{name} {x(M)} => {x(msg)}\nmessage-{name} {x(M[:31])} => {'fail' if prefix else x(M[:31])}")
    print(f"Blind-{name} {n} {e} {x(M)} {x(salt)} {r} => {o(z)} {inv}\nBlind-{name} {n} {e} {x(M)} fail {r} => fail")
    print(f"Blind-{name} {n} {e} {x(M)} {x(salt)} {p} => fail")
    print(f"Blind-{name} {n >> bits - least + 1 | 1} {e} {x(M)} {x(salt)} 1 => fail")
    # A modulus of the same length with small factors, which the encoded message may share.
    n1 = n - n % 30 - 15
    print(f"Blind-{name} {n1} {e} {x(M)} {x(salt)} 2 => "
          + (f"{o(m * pow(2, e, n1) % n1)} {pow(2, -1, n1)}" if math.gcd(m, n1) == 1 else "fail"))
    for v, want in (z, o(blind_sig)), (0, o(0)), (n - 1, o(n - 1)), (n, "fail"):
        print(f"BlindSign {n} {e} {o(v)} {n} {d} => {want}")
    print(f"BlindSign {n} {e} x00{o(z)[1:]} {n} {d} => {o(blind_sig)}\nBlindSign {n} {e} x01 {n} {d} => {o(1)}")
    print(f"BlindSign {n} {e} {o(z)} {n} {d + 1} => fail\nBlindSign {n} {e} {o(n)} {n + 1} 1 => fail")
    for b, j, want in ((o(blind_sig), inv, x(sig)), (o(blind_sig), inv + n, x(sig)), (o(blind_sig), inv + 1, "fail"),
                       ("x00" + o(blind_sig)[1:], inv, "fail"), ("x01", s, "fail"), (o(1), s, x(sig))):
        print(f"Finalize-{name} {n} {e} {x(M)} {b} {j} => {want}")
    print(f"Finalize-{name} {n} {e} {x(M + b'0')} {o(blind_sig)} {inv} => fail")
    print(f"Verify-{name} {n} {e} {x(M)} {x(sig)} => 1\nVerify-{name} {n} {e} {x(M + b'0')} {x(sig)} => 0")
    a, b = rng.randrange(300), rng.randrange(1, 300)
    coprime = math.gcd(a, b) == 1
    print(f"numbers {a} {b} => {b.bit_length()} {pow(a, -1, b) if coprime else 'fail'} {int(coprime)}")
    a, b, c = (rng.randrange(4) for _ in range(3))
    print(f"uniform {a} {b} {c} => {int(a <= c < b)}")
    print(f"slice {x(sig[:c])} {a} {b} => {x(sig[a:b + 1]) if a <= b + 1 <= c else 'fail'}")
