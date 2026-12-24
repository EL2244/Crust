#!/usr/bin/env python3
"""Sp800132.py SEED COUNT: vectors on random inputs from Python's hashlib, whose outputs are cut to kLen bits,
and for 5.4 from the KDF and the GCM of the package cryptography."""
import hashlib, random, sys
from cryptography.hazmat.primitives import hashes
from cryptography.hazmat.primitives.ciphers.aead import AESGCM
from cryptography.hazmat.primitives.kdf.kbkdf import CounterLocation, KBKDFHMAC, Mode
rng = random.Random(int(sys.argv[1]))  # Python's Mersenne Twister
NAMES = {"SHA-1": "sha1", "SHA-224": "sha224", "SHA-256": "sha256", "SHA-384": "sha384", "SHA-512": "sha512",
         "SHA-512/224": "sha512_224", "SHA-512/256": "sha512_256", "SHA3-224": "sha3_224", "SHA3-256": "sha3_256",
         "SHA3-384": "sha3_384", "SHA3-512": "sha3_512"}
x, bits = lambda *v: " ".join("x" + s.hex() for s in v), lambda s: "".join(f"{b:08b}" for b in s)
kdf = lambda label, K, n: bits(KBKDFHMAC(hashes.SHA256(), Mode.CounterMode, n, 4, 4, CounterLocation.BeforeFixed,
                                         label, b"", None).derive(K))
pair = lambda C: x(C[:-16], C[-16:])

for _ in range(int(sys.argv[2])):
    mk, label, n = rng.randbytes(rng.randrange(14, 70)), rng.randbytes(rng.randrange(9)), rng.randrange(1, 70)
    print(f"Option1b {x(label, mk)} {8 * n} => b{kdf(label, mk, n)}")
    m = rng.randrange(1, len(mk) + 1)
    start, k = rng.randrange(8 * (len(mk) - m) + 1), rng.randrange(1, 8 * n + 1)
    portion, last = bits(mk)[start:start + 8 * m], rng.randrange(8 * n - k + 1)
    for op in "Option1a", "Option2a":
        print(f"{op} b{bits(mk)} {start} {8 * m} => b{portion}")
    material = kdf(label, int(portion, 2).to_bytes(m, "big"), n)
    print(f"Option2b {x(label)} b{bits(mk)} {start} {8 * m} {8 * n} {last} {k} => b{material[last:last + k]}")
    (K, IV, A), (K2, IV2, A2) = ([rng.randbytes(j) for j in (16, 12, rng.randrange(20))] for _ in range(2))
    DPK = rng.randbytes(n)
    C = AESGCM(K).encrypt(IV, DPK, A)
    print(f"protectDPK {x(IV, A, K, DPK)} => {pair(C)}")
    print(f"recoverDPK {x(IV, A, K)} {pair(C)} {8 * n} => b{bits(DPK)}")
    print(f"reprotect {x(IV, A, IV2, A2, K, K2)} {pair(C)} => {pair(AESGCM(K2).encrypt(IV2, DPK, A2))}")
    print(f"recoverDPK {x(IV, A, K2)} {pair(C)} {8 * n} => fail")
    print(f"reprotect {x(IV, A, IV2, A2, K2, K)} {pair(C)} => fail")
    for k in 8 * n - 1, 8 * n + 1:
        print(f"recoverDPK {x(IV, A, K)} {pair(C)} {k} => fail")
    for op, name in NAMES.items():
        n = hashlib.new(name).digest_size
        P, S, C = rng.randbytes(rng.randrange(150)), rng.randbytes(rng.randrange(16, 80)), rng.randrange(1, 6)
        kLen = rng.choice([112, 8 * n - 1, 8 * n, 8 * n + 1, 16 * n, rng.randrange(112, 40 * n)])
        mk = int.from_bytes(hashlib.pbkdf2_hmac(name, P, S, C, -(-kLen // 8)), "big") >> -kLen % 8 << -kLen % 8
        print(f"PBKDF-{op} x{P.hex()} x{S.hex()} {C} {kLen} => x{mk.to_bytes(-(-kLen // 8), 'big').hex()}")
        i = rng.randrange(1, 300)
        print(f"T-{op} x{P.hex()} x{S.hex()} {C} {i} => x{hashlib.pbkdf2_hmac(name, P, S, C, i * n)[-n:].hex()}")
