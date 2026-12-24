#!/usr/bin/env python3
"""Sp800132Second.py SEED COUNT: vectors on random inputs from hashlib and, for 5.4, from slices of strings of bits.
Python's Mersenne Twister draws the inputs."""
import hashlib, random, sys
rng = random.Random(int(sys.argv[1]))
x = lambda s: "x" + s.hex()
string = lambda n: "".join(rng.choice("01") for _ in range(n))
msb = lambda s: "".join(f"{b:08b}" for b in s)
mask = lambda K, X: "".join(str(int(b) ^ K.count("1") % 2) for b in X)
NAMES = ["SHA-1", "SHA2-224", "SHA2-256", "SHA2-384", "SHA2-512", "SHA2-512/224", "SHA2-512/256",
         "SHA3-224", "SHA3-256", "SHA3-384", "SHA3-512"]

def path(m, n):
    """A path, and the function from master keys to keys."""
    if rng.randrange(2):
        s = rng.randrange(m - n + 1)
        return f"{s}", lambda mk: mk[s:s + n]
    a = rng.randrange(n, m + 1)
    s, t = rng.randrange(m - a + 1), rng.randrange(2 * a - n + 1)
    return f"{s} {a} {t}", lambda mk: (mk[s:s + a] + mask("1", mk[s:s + a]))[t:t + n]

for _ in range(int(sys.argv[2])):
    name = rng.choice(NAMES)
    lib = name.lower().replace("sha2-", "sha").replace("sha-", "sha").replace("-", "_").replace("/", "_")
    P, S = (rng.randbytes(rng.choice([least, 64, 65, 128, 129, 145, rng.randrange(least, 150)])) for least in (0, 16))
    C, kLen = rng.randrange(1, 12), rng.randrange(112, 1200)
    mk = hashlib.pbkdf2_hmac(lib, P, S, C, -(-kLen // 8))
    print(f"pbkdf-{name} {x(P)} {x(S)} {C} {8 * len(mk)} => {x(mk)}")
    if kLen % 8:
        print(f"pbkdf-{name} b{msb(P)} b{msb(S)} {C} {kLen} => b{msb(mk)[:kLen]}")
    i = rng.getrandbits(32)
    print(f"int {i} => b{msb(i.to_bytes(4))}")
    purpose, rv = string(rng.randrange(20)), rng.randbytes(rng.randrange(16, 20))
    print(f"salt b{purpose} {x(rv)} => b{purpose}{msb(rv)}")
    print(f"portion b{msb(rv)} b{purpose}{msb(rv)}{string(rng.randrange(3))} => b1")
    m, k, DPK = rng.randrange(112, 200), rng.randrange(1, 112), rng.randbytes(rng.randrange(1, 9))
    old, new, (p, key) = string(m), string(m), path(m, k)
    stored = key(old) + mask(key(old), msb(DPK))
    s = rng.randrange(m - k + 1)
    print(f"option1a b{old} {k} {s} => b{old[s:s + k]}")
    print(f"option1b b{old} => b{old}{mask('1', old)}")
    print(f"create b{old} {x(DPK)} {k} {p} => b{stored}")
    print(f"option2 b{old} b{stored} {8 * len(DPK)} {k} {p} => b{msb(DPK)}")
    print(f"option2 b{old} b{stored} {8 * len(DPK) - 1} {k} {p} => fail")
    print(f"reprotect b{old} b{new} b{stored} {k} {p} => b{key(new)}{mask(key(new), msb(DPK))}")
    if key(old) != key(new):
        print(f"option2 b{new} b{stored} {8 * len(DPK)} {k} {p} => fail")
        print(f"reprotect b{new} b{old} b{stored} {k} {p} => fail")
