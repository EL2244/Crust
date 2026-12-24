#!/usr/bin/env python3
"""Rfc8018.py SEED COUNT: vectors on random inputs from Python's hashlib and hmac, PyCryptodome and the openssl command.
These have no RC5 and no PBMAC1, which are put together here from a random permutation, CBC, PBKDF2 and HMAC."""
import hashlib, hmac, os, random, subprocess, sys
from Crypto.Cipher import ARC2, DES
from Crypto.Hash import MD2, SHA1
from Crypto.IO._PBES import PBES2
from Crypto.Protocol.KDF import PBKDF1
from Crypto.Util.Padding import pad, unpad
from Crypto.Util.asn1 import DerInteger, DerNull, DerObjectId, DerOctetString, DerSequence
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../convert"))
from Rfc8018 import PRFS, both
rng = random.Random(int(sys.argv[1]))  # Python's Mersenne Twister
NAMES = {"SHA-1": "sha1", "SHA-224": "sha224", "SHA-256": "sha256", "SHA-384": "sha384", "SHA-512": "sha512",
         "SHA-512/224": "sha512_224", "SHA-512/256": "sha512_256", "SHA3-256": "sha3_256"}
x, xor = lambda s: "x" + s.hex(), lambda a, b: bytes(c ^ d for c, d in zip(a, b))
seq, oid, octets = lambda *v: DerSequence(list(v)).encode(), lambda s: DerObjectId(s).encode(), \
    lambda s: DerOctetString(s).encode()
RSADSI = "1.2.840.113549."

def openssl(*args, input=None):
    return subprocess.run(["openssl", *args, "-provider", "default", "-provider", "legacy"], input=input,
                          capture_output=True, check=True).stdout

def attempt(f):
    try:
        return x(f())
    except ValueError:
        return "fail"

def kdf(S, c, dkLen, prf):
    return seq(oid(RSADSI + "1.5.12"), seq(octets(S), c, *[dkLen] * bool(dkLen),
                                           *[seq(oid(RSADSI + f"2.{prf}"), DerNull().encode())] * (prf != 7)))

for _ in range(int(sys.argv[2])):
    P, S, c = rng.randbytes(rng.randrange(150)), rng.randbytes(rng.randrange(80)), rng.choice([1, 2, 3, rng.randrange(1, 20)])
    for op, name in NAMES.items():
        n = hashlib.new(name).digest_size
        dkLen = rng.choice([1, n - 1, n, n + 1, 2 * n, rng.randrange(1, 5 * n)])
        print(f"PBKDF2-{op} {x(P)} {x(S)} {c} {dkLen} => {x(hashlib.pbkdf2_hmac(name, P, S, c, dkLen))}")
        i = rng.randrange(1, 300)
        F = [bytes(n)] + [hashlib.pbkdf2_hmac(name, P, S, j, i * n)[-n:] for j in range(1, c + 1)]
        print(f"F-{op} {x(P)} {x(S)} {c} {i} =>", *(x(xor(a, b)) for a, b in zip(F, F[1:])), x(F[-1]))
    print(f"deterministicSalt-SHA-256 {x(P)} {x(S)} {c} {dkLen} => {x(hashlib.pbkdf2_hmac('sha256', P, S, c, dkLen))}")
    S, dkLen = rng.randbytes(8), rng.choice([1, 19, 20, 21, rng.randrange(1, 21)])
    print(f"PBKDF1-SHA-1 {x(P)} {x(S)} {c} {dkLen} =>", x(PBKDF1(P, S, dkLen, c, SHA1)) if dkLen <= 20 else "fail")
    M = rng.randbytes(rng.randrange(50))
    for k in 8, 16:
        print(f"PS {k} {x(M)} => {x(pad(M, k)[len(M):])}")
        EM = pad(M, k)
        for i in -1, -EM[-1], rng.randrange(len(EM)):
            changed = bytearray(EM)
            changed[i] = rng.choice([0, 1, k, k + 1, EM[i] ^ 1])
            print(f"separate {k} {x(changed)} => {attempt(lambda: unpad(bytes(changed), k))}")

    # Keys that OpenSSL encrypts.
    key = openssl("genpkey", "-outform", "DER", "-algorithm", rng.choice(["ed25519", "ed448", "x448"]))
    password = bytes(rng.choices(b"abcdefXYZ0123456789", k=rng.randrange(4, 30)))
    prf = lambda: ["-v2prf", "hmacWith" + rng.choice(list(PRFS.values())).upper().replace("_", "-")]
    for scheme in [["-v1", v] for v in ("PBE-MD5-DES", "PBE-MD5-RC2-64", "PBE-SHA1-DES", "PBE-SHA1-RC2-64")] + [
            ["-v2", v, *prf()] for v in ("des", "des3", "rc2", "rc2-64", "rc2-40", "aes128", "aes192", "aes256")]:
        info = openssl("pkcs8", "-topk8", "-inform", "DER", "-outform", "DER", "-iter", str(c + 1), *scheme,
                       "-passout", "pass:" + password.decode(), input=key)
        print(*both(info, password, key), sep="\n")
    for cipher in "DES-EDE3", "AES128", "AES192", "AES256":
        scheme = f"PBKDF2WithHMAC-{rng.choice(['SHA1', 'SHA256', 'SHA512-224', 'SHA512-256'])}And{cipher}-CBC"
        info = PBES2.encrypt(M, P, scheme, {"iteration_count": c, "salt_size": rng.randrange(1, 40)}, rng.randbytes)
        print(*both(info, P, M), sep="\n")
    DK = PBKDF1(P, S, 16, c, MD2)
    for n, cipher in (1, DES.new(DK[:8], 2, DK[8:])), (4, ARC2.new(DK[:8], 2, DK[8:], effective_keylen=64)):
        alg = seq(oid(RSADSI + f"1.5.{n}"), seq(octets(S), c))
        print(*both(seq(alg, octets(cipher.encrypt(pad(M, 8)))), P, M), sep="\n")
    bits, dkLen, IV = rng.choice([256, 1024, rng.randrange(256, 1025)]), rng.choice([5, 128, rng.randrange(5, 129)]), rng.randbytes(8)
    C = ARC2.new(hashlib.pbkdf2_hmac("sha1", P, S, c, dkLen), 2, IV, effective_keylen=bits).encrypt(pad(M, 8))
    alg = seq(oid(RSADSI + "1.5.13"), seq(kdf(S, c, dkLen, 7), seq(oid(RSADSI + "3.2"), seq(bits, octets(IV)))))
    print(*both(seq(alg, octets(C)), P, M), sep="\n")

    for k in 8, 16:
        rounds, dkLen, IV = rng.choice([8, 127, rng.randrange(8, 128)]), rng.choice([1, 256, 16]), rng.choice([None, rng.randbytes(k)])
        K, EM, C, pairs = hashlib.pbkdf2_hmac("sha1", P, S, c, dkLen), pad(M, k), IV or bytes(k), ""
        for i in range(0, len(EM), k):
            X, Y, name = xor(EM[i:i + k], C[-k:]), rng.randbytes(k), b"RC5-%d" % rounds
            C, pairs = C + Y, pairs + f" {x(name + K + X)} {x(Y)} {x(name + b'-inverse' + K + Y)} {x(X)}"
        alg = seq(oid(RSADSI + "1.5.13"), seq(kdf(S, c, dkLen, 7), seq(
            oid(RSADSI + "3.9"), seq(16, rounds, 8 * k, *[octets(IV or b"")] * bool(IV)))))
        print(f"PBES2-Encryption {x(alg)} {x(P)} {x(M)}{pairs} => {x(C[k:])}")
        print(f"PBES2-Decryption {x(alg)} {x(P)} {x(C[k:])}{pairs} => {x(M)}")

    (prf, name), (mac, name2), dkLen = *rng.choices(list(PRFS.items()), k=2), rng.randrange(1, 200)
    alg = seq(oid(RSADSI + "1.5.14"), seq(kdf(S, c, dkLen, prf), seq(oid(RSADSI + f"2.{mac}"), DerNull().encode())))
    T = hmac.digest(hashlib.pbkdf2_hmac(name, P, S, c, dkLen), M, name2)
    print(f"PBMAC1 {x(alg)} {x(P)} {x(M)} => {x(T)}")
    for tag in T, T[:-1], T + b"\0", xor(T, bytes(len(T) - 1) + b"\1"):
        print(f"PBMAC1 {x(alg)} {x(P)} {x(M)} {x(tag)} => {int(tag == T)}")
