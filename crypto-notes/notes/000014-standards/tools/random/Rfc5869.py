#!/usr/bin/env python3
"""Rfc5869.py SEED COUNT: vectors on random inputs from the HKDF of the openssl command."""
import hashlib, random, subprocess, sys
rng = random.Random(int(sys.argv[1]))
NAMES = {"SHA-1": "SHA1", "SHA-224": "SHA224", "SHA-256": "SHA256", "SHA-384": "SHA384", "SHA-512": "SHA512",
         "SHA-512/224": "SHA512-224", "SHA-512/256": "SHA512-256", "SHA3-256": "SHA3-256"}

def hkdf(mode, name, L, **values):
    options = [f"digest:{name}", f"mode:{mode}_ONLY"] + [f"hex{k}:{v.hex()}" for k, v in values.items() if v]
    r = subprocess.run(["openssl", "kdf", "-binary", "-keylen", str(L), *(x for o in options for x in ("-kdfopt", o)),
                        "HKDF"], capture_output=True)
    return "x" + r.stdout.hex() if r.returncode == 0 else "fail"

for _ in range(int(sys.argv[2])):
    for op, name in NAMES.items():
        n = hashlib.new(name.replace("-", "_").lower()).digest_size
        salt, IKM, info = rng.randbytes(rng.randrange(200)), rng.randbytes(rng.randrange(1, 200)), rng.randbytes(rng.randrange(99))
        print(f"HKDF-Extract-{op} x{salt.hex()} x{IKM.hex()} => {hkdf('EXTRACT', name, n, salt=salt, key=IKM)}")
        print(f"HKDF-Extract-{op} x{IKM.hex()} => {hkdf('EXTRACT', name, n, key=IKM)}")
        PRK, L = rng.randbytes(rng.choice([n, n + 1, n + rng.randrange(200)])), rng.choice([1, n - 1, n, n + 1, rng.randrange(1, 5 * n), 255 * n + 1])
        print(f"HKDF-Expand-{op} x{PRK.hex()} x{info.hex()} {L} => {hkdf('EXPAND', name, L, key=PRK, info=info)}")
        T = hkdf("EXPAND", name, 3 * n, key=PRK, info=info)[1:]
        print(f"HKDF-T-{op} x{PRK.hex()} x{info.hex()} 3 =>", *("x" + T[2 * n * i:2 * n * i + 2 * n] for i in range(3)))
