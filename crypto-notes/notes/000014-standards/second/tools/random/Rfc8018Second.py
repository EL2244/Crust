#!/usr/bin/env python3
"""Rfc8018Second.py SEED COUNT: vectors on random inputs from hashlib, hmac and the package pycryptodome. Python's
Mersenne Twister draws the inputs. RC5, which the package lacks, is replaced by keyed DES and AES in the codebook."""
import hashlib, hmac, random, sys
from Crypto.Cipher import AES, ARC2, DES, DES3
from Crypto.Hash import MD2, MD5, SHA1
from Crypto.IO._PBES import PBES2
from Crypto.Protocol.KDF import PBKDF1
from Crypto.Util.asn1 import DerInteger, DerNull, DerObjectId, DerOctetString, DerSequence
from Crypto.Util.Padding import pad
rng = random.Random(int(sys.argv[1]))
x = lambda s: "x" + s.hex()
some = lambda: rng.randbytes(rng.choice([0, 1, 7, 8, 15, 16, 17, 63, 64, 65, 127, 128, 129, rng.randrange(200)]))
flip = lambda s: (int.from_bytes(s) ^ 1 << rng.randrange(8 * len(s))).to_bytes(len(s))
seq = lambda *a: DerSequence([v for v in a if v is not None]).encode()
oid, octets = lambda s: DerObjectId(s).encode(), lambda s: DerOctetString(s).encode()
integer, NULL = lambda i: DerInteger(i).encode(), DerNull().encode()
HASHES = [("SHA-1", "sha1"), ("SHA-224", "sha224"), ("SHA-256", "sha256"), ("SHA-384", "sha384"),
          ("SHA-512", "sha512"), ("SHA-512/224", "sha512_224"), ("SHA-512/256", "sha512_256")]
RSA, NIST = "1.2.840.113549.", "2.16.840.1.101.3.4.1."

def book(label, ecb, C):
    k = ecb.block_size
    return b"".join(label + ecb.decrypt(C[i:i + k]) + C[i:i + k] for i in range(0, len(C), k))

def both(head, M, C, tail=""):
    print(f"{head} 0 {x(M)}{tail} => {x(C)}")
    print(f"{head} 1 {x(C)}{tail} => {x(M)}")
    print(f"{head} 1 {x(C[:-1])}{tail} => fail 2")
    print(f"{head} 1 x{tail} => fail 2")

def kdf(S, c, n, h):
    return seq(oid(RSA + "1.5.12"), seq(octets(S), integer(c), n and integer(n),
                                        seq(oid(RSA + f"2.{7 + h}"), rng.choice([NULL, None])) if h else None))

for _ in range(int(sys.argv[2])):
    P, S, M, c, h = some(), some(), some(), rng.randrange(1, 20), rng.randrange(7)
    (name, lib), n = HASHES[h], rng.choice([1, 19, 20, 21, 28, 32, 33, 64, 65, rng.randrange(1, 300)])
    print(f"pbkdf2-{name} {x(P)} {x(S)} {c} {n} => {x(hashlib.pbkdf2_hmac(lib, P, S, c, n))}")
    print(f"derived-salt-{name} {x(P)} {x(M)} {c} 8 => {x(hashlib.pbkdf2_hmac(lib, P, M, c, 8))}")
    S8, m = rng.randbytes(8), rng.randrange(1, 21)
    print(f"pbkdf1-SHA-1 {x(P)} {x(S8)} {c} {m} => {x(PBKDF1(P, S8, m, c, SHA1))}")
    T = P + S
    for _ in range(c):
        T = hashlib.sha1(T).digest()
    print(f"pbkdf1-SHA-1 {x(P)} {x(S)} {c} {m} => {x(T[:m])}")
    # PBES1
    for arc, H, cipher in ((1, MD2, DES), (4, MD2, ARC2), (3, MD5, DES), (6, MD5, ARC2), (10, SHA1, DES), (11, SHA1, ARC2)):
        DK, T, pairs = PBKDF1(P, S8, 16, c, H), P + S8, ""
        for _ in range(c):
            pairs += f" {x(T)} {x(T := H.new(T).digest())}"
        extra = {"effective_keylen": 64} if cipher is ARC2 else {}
        C = cipher.new(DK[:8], cipher.MODE_CBC, DK[8:], **extra).encrypt(pad(M, 8))
        ecb, a = cipher.new(DK[:8], cipher.MODE_ECB, **extra), seq(oid(RSA + f"1.5.{arc}"), seq(octets(S8), integer(c)))
        entries = book((b"\2\0\x40" if extra else b"\1\0\0") + DK[:8], ecb, C)
        if H is SHA1:
            both(f"id-pbes1 {x(a)} 1 {x(entries)} {x(P)}", M, C)
            both(f"pbes1-SHA-1 {x(book(DK[:8], ecb, C))} {x(P)} {x(S8)} {c}", M, C)
        else:
            both(f"id-pbes1-{H.__name__[-3:]}-table 16 16 1000 6 {x(a)} 1 {x(entries)} {x(P)}", M, C, pairs)
    # PBES2
    schemes = [(NIST + "2", 16, AES), (NIST + "22", 24, AES), (NIST + "42", 32, AES), ("1.3.14.3.2.7", 8, DES),
               (RSA + "3.7", 24, DES3), (RSA + "3.2", rng.randrange(5, 129), ARC2), (RSA + "3.9", rng.randrange(1, 257), None)]
    for arc, n, cipher in schemes:
        K, extra = hashlib.pbkdf2_hmac(lib, P, S, c, n), {}
        key, label = K, {AES: b"", DES: b"\1\0\0", DES3: b"\3\0\0"}.get(cipher)
        if cipher is None:
            cipher, rounds = rng.choice([DES, AES]), rng.randrange(8, 128)
            key, label = hashlib.sha256(K).digest()[:cipher.block_size], bytes([5 + (cipher is AES), 0, rounds])
        iv = rng.randbytes(cipher.block_size)
        params = octets(iv)
        if cipher is ARC2:
            bits, version = rng.choice([(40, 160), (64, 120), (128, 58), (256, 256), (1024, 1024), (777, 777)])
            extra, label, params = {"effective_keylen": bits}, b"\2" + bits.to_bytes(2), seq(integer(version), params)
        elif key is not K:
            iv, params = rng.choice([(iv, params), (bytes(len(iv)), None)])
            params = seq(integer(16), integer(rounds), integer(8 * len(iv)), params)
        C = cipher.new(key, cipher.MODE_CBC, iv, **extra).encrypt(pad(M, len(iv)))
        entries = book(label + K, cipher.new(key, cipher.MODE_ECB, **extra), C) if label else b""
        a = seq(oid(RSA + "1.5.13"), seq(kdf(S, c, rng.choice([n, None]), h), seq(oid(arc), params)))
        both(f"id-pbes2 {x(a)} {n} {x(entries)} {x(P)}", M, C)
        a = seq(oid(RSA + "1.5.13"), seq(kdf(S, c, n + 1, h), seq(oid(arc), params)))
        print(f"id-pbes2 {x(a)} {n} {x(entries)} {x(P)} 1 {x(C)} => fail")
        if not label:
            both(f"pbes2-{name} {n} {x(iv)} {x(P)} {x(S)} {c}", M, C)
    n, short = rng.choice([16, 24, 32]), ["SHA1", "SHA224", "SHA256", "SHA384", "SHA512", "SHA512-224", "SHA512-256"][h]
    info = DerSequence().decode(PBES2.encrypt(M, P, f"PBKDF2WithHMAC-{short}AndAES{8 * n}-CBC",
                                              {"iteration_count": c}, rng.randbytes))
    both(f"id-pbes2 {x(info[0])} {n} x {x(P)}", M, DerOctetString().decode(info[1]).payload)
    # PBMAC1
    g, n = rng.randrange(7), rng.choice([1, 20, 64, 65, 128, 129, 200])
    T = hmac.digest(hashlib.pbkdf2_hmac(lib, P, S, c, n), M, HASHES[g][1])
    a = seq(oid(RSA + "1.5.14"), seq(kdf(S, c, rng.choice([n, None]), h), seq(oid(RSA + f"2.{7 + g}"), NULL)))
    for head in f"pbmac1-{name} {g} {n} {x(P)} {x(S)} {c} {x(M)}", f"id-pbmac1 {x(a)} {n} {x(P)} {x(M)}":
        print(f"{head} => {x(T)}")
        for tag, verdict in (T, 1), (flip(T), 0), (T[:-1], 0), (T + b"\0", 0), (b"", 0):
            print(f"{head} {x(tag)} => {verdict}")
    k = rng.randrange(1, 256)
    print(f"pad {k} {x(M)} => {x(pad(M, k))}")
    print(f"separate {k} {x(pad(M, k))} => {x(M)}")
    i = rng.getrandbits(32)
    print(f"int {i} => {x(i.to_bytes(4))}")
