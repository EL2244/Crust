#!/usr/bin/env python3
"""Rfc7914.py SEED COUNT: vectors on random inputs from Python's hashlib and hmac, PyCryptodome and the openssl command.
These have no PBMAC1, which is put together here from scrypt and HMAC."""
import hashlib, hmac, os, random, subprocess, sys
from Crypto.IO._PBES import PBES2
from Crypto.Protocol.KDF import scrypt
from Crypto.Util.asn1 import DerObjectId, DerOctetString, DerSequence
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../convert"))
from Rfc8018 import both
rng = random.Random(int(sys.argv[1]))  # Python's Mersenne Twister
openssl = lambda *args, input=None: subprocess.run(["openssl", *args], input=input, capture_output=True, check=True).stdout
seq, oid = lambda *v: DerSequence(list(v)).encode(), lambda s: DerObjectId(s).encode()

for _ in range(int(sys.argv[2])):
    P, S = rng.randbytes(rng.randrange(100)), rng.randbytes(rng.randrange(100))
    N, r, p, dkLen = 2 ** rng.randrange(1, 6), rng.randrange(1, 5), rng.randrange(1, 4), rng.choice([1, 32, 33, rng.randrange(1, 99)])
    print(f"scrypt x{P.hex()} x{S.hex()} {N} {r} {p} {dkLen} => x{hashlib.scrypt(P, salt=S, n=N, r=r, p=p, dklen=dkLen).hex()}")
    print(f"scrypt x{S.hex()} x{P.hex()} {N} {r} {p} {dkLen} => x{scrypt(S, P, dkLen, N, r, p).hex()}")
    c = rng.randrange(1, 9)
    print(f"PBKDF2-HMAC-SHA256 x{P.hex()} x{S.hex()} {c} {dkLen} => x{hashlib.pbkdf2_hmac('sha256', P, S, c, dkLen).hex()}")
    key, password = openssl("genpkey", "-outform", "DER", "-algorithm", "ed25519"), S.hex()[:20] + "pass"
    info = openssl("pkcs8", "-topk8", "-inform", "DER", "-outform", "DER", "-scrypt", "-scrypt_N", str(N), "-scrypt_r", str(r),
                   "-scrypt_p", str(p), "-passout", "pass:" + password, input=key)
    print(*both(info, password.encode(), key), sep="\n")
    options = {"iteration_count": N, "block_size": r, "parallelization": p}
    print(*both(PBES2.encrypt(S, P, "scryptAndAES192-CBC", options, rng.randbytes), P, S), sep="\n")
    print(*both(PBES2.encrypt(S, P, "PBKDF2WithHMAC-SHA256AndAES128-CBC", options, rng.randbytes), P, S), sep="\n")
    kdf = seq(oid("1.3.6.1.4.1.11591.4.11"), seq(DerOctetString(S).encode(), N, r, p, dkLen))
    alg = seq(oid("1.2.840.113549.1.5.14"), seq(kdf, seq(oid("1.2.840.113549.2.9"))))
    T = hmac.digest(hashlib.scrypt(P, salt=S, n=N, r=r, p=p, dklen=dkLen), S, "sha256")
    print(f"PBMAC1 x{alg.hex()} x{P.hex()} x{S.hex()} => x{T.hex()}")
