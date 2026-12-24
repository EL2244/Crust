#!/usr/bin/env python3
"""Rfc9458Second.py SEED COUNT: random exchanges on HPKE, HMAC and the AEAD algorithms of the packages pycryptodome and
cryptography, and random formats. Random choices come from Python's Mersenne Twister."""
import random, sys
from unittest.mock import patch
from Crypto.Protocol import HPKE
from Crypto.PublicKey import ECC
from cryptography.hazmat.primitives import hashes
from cryptography.hazmat.primitives.ciphers.aead import AESGCM, ChaCha20Poly1305
from cryptography.hazmat.primitives.kdf.hkdf import HKDF
rng = random.Random(int(sys.argv[1]))
out = lambda *words: print(*("x" + w.hex() if isinstance(w, bytes) else w for w in words))
some = lambda n=40: rng.randbytes(rng.choice([0, 1, rng.randrange(n)]))
flip = lambda s, a=0: (lambda i: s[:i] + bytes([s[i] ^ 1 << rng.randrange(8)]) + s[i + 1:])(rng.randrange(a, len(s)))
KEM = {16: ("P-256", 1, 65), 17: ("P-384", 2, 97), 18: ("P-521", 3, 133), 32: ("Curve25519", 1, 32), 33: ("Curve448", 3, 56)}
HASH = {1: hashes.SHA256(), 2: hashes.SHA384(), 3: hashes.SHA512()}
AEAD = {1: (AESGCM, 16), 2: (AESGCM, 32), 3: (ChaCha20Poly1305, 32)}

def pair(kem):
    """The key, the private key as the runner reads it, and the public key."""
    curve, _, n = KEM[kem]
    sk = rng.randrange(1, int(ECC._curves[curve].order)) if kem < 32 else rng.randbytes(n)
    key = ECC.construct(curve=curve, **{"d" if kem < 32 else "seed": sk})
    return key, sk, key.public_key().export_key(format="SEC1" if kem < 32 else "raw")

encode = lambda i, kem, pk, n, *words: bytes([i]) + kem.to_bytes(2) + pk + (4 * n).to_bytes(2) + b"".join(w.to_bytes(4) for w in words)
frame = lambda parts: b"".join(len(p).to_bytes(2) + p for p in parts)

def config(kem=None):
    kem, n = kem or rng.choice(list(KEM)), rng.randrange(1, 5)
    return rng.randrange(256), kem, rng.randbytes(KEM.get(kem, (0, 0, 9))[2]), n, *(rng.randrange(2**32) for _ in range(n))

def formats():
    c = config()
    X, at = encode(*c), 3 + len(c[2])
    out("config", *c, "=>", X), out("readConfig", X, "=>", *c)
    for bad in X + b"0", X + b"0000", X[:-1], X[:-4], X[:at + 1], X[:2], X[:at] + b"\0\0", X[:at] + b"\0\6" + bytes(6):
        out("readConfig", bad, "=> fail 0"), out("readCollection 0", frame([X, bad]), "=> fail")
    good, unknown = [config() for _ in range(rng.randrange(1, 4))], encode(*config(rng.choice([1, 19, 0x4242])))
    parts, words = [encode(*g) for g in good], [w for g in good for w in g]
    out("readConfig", unknown, "=> fail 1")
    out("collection", len(good), *words, "=>", frame(parts)), out("frames", frame(parts), "=>", *parts)
    k = rng.randrange(len(parts) + 1)
    for strict in 0, 1:
        out("readCollection", strict, frame(parts), "=>", *words)
        out("readCollection", strict, frame(parts[:k] + [unknown] + parts[k:]), "=>", *(["fail"] if strict else words))
        for bad in frame(parts)[:-1], frame(parts) + b"\0", frame(parts + [b""]), parts[0]:
            out("readCollection", strict, bad, "=> fail")
    X, i = some(), rng.randrange(9)
    w = rng.randrange(9)
    out("word", X, i, w, "=>", *([X[i:i + w], int.from_bytes(X[i:i + w])] if i + w <= len(X) else ["fail"]))

def exchange(kem):
    kdf, aead, key_id, labels, request, response = KEM[kem][1], rng.choice([1, 2, 3]), rng.randrange(256), (some(), some()), some(99), some(99)
    (R, skR, pkR), (E, skE, enc) = pair(kem), pair(kem)
    hdr, (cipher, Nk) = bytes([key_id]) + kem.to_bytes(2) + kdf.to_bytes(2) + aead.to_bytes(2), AEAD[aead]
    with patch.object(ECC, "generate", lambda curve: E):
        sender = HPKE.new(receiver_key=R.public_key(), aead_id=HPKE.AEAD(aead), info=labels[0] + b"\0" + hdr)
    X, secret = hdr + enc + sender.seal(request), sender.export(labels[1], Nk)
    suite, word, other = (kem, kdf, aead), kdf << 16 | aead, (kem, kdf, aead % 3 + 1)
    client = lambda *c, suite=suite: ("encapsulateRequest", *labels, *suite, encode(*c), request, skE, "=>")
    out(*client(key_id, kem, pkR, 2, 7, word), X, enc, secret)
    out(*client(key_id, kem, pkR, 2, 7, word, suite=other), "fail")
    out(*client(key_id, kem, bytes(len(pkR)), 1, word), "fail")
    out(*client(key_id, 16 if kem == 32 else 32, bytes(65 if kem == 32 else 32), 1, word), "fail")
    stranger = (key_id, 33 if kem == 32 else 32, 1, 1, bytes(56 if kem == 32 else 32))
    gateway = lambda *rows: ("decapsulateRequest", *labels, len(rows), *(w for r in rows for w in r))
    row = (key_id, *suite, skR)
    out(*gateway(stranger, (key_id, *other, skR), (key_id ^ 1, *suite, skE), row), X, "=>", request, enc, secret)
    out(*gateway((key_id ^ 1, *suite, skR), stranger), X, "=> fail 1")
    out(*gateway(stranger, (key_id, *other, skR)), X, "=> fail 2")
    out(*gateway((key_id, *suite, skE)), X, "=> fail 3")
    out(*gateway(row), flip(X, 7 + len(enc)), "=> fail 3")
    for n, error in (rng.randrange(7), 0), (7, 0), (6 + len(enc), 0), (7 + len(enc), 3):
        out(*gateway(row), X[:n], "=> fail", error)
    kdf = rng.choice([1, 2, 3])  # any KDF with any KEM
    nonce, state = rng.randbytes(Nk), (kem, kdf, aead, enc, secret)
    key, iv = (HKDF(HASH[kdf], n, enc + nonce, label).derive(secret) for n, label in ((Nk, b"key"), (12, b"nonce")))
    Y = nonce + cipher(key).encrypt(iv, response, b"")
    out("keys", *state, nonce, "=>", HKDF.extract(HASH[kdf], enc + nonce, secret), key, iv, b"")
    out("encapsulateResponse", *state, response, nonce, "=>", Y), out("encapsulateResponse", *state, response, "fail => fail")
    out("decapsulateResponse", *state, Y, "=>", response)
    for bad in flip(Y), Y[:-1], Y[:Nk], Y[:Nk - 1]:
        out("decapsulateResponse", *state, bad, "=> fail")

for n, npk in (16383, 0), (16384, 0), (16382, 2), (16382, 3):  # the greatest lengths
    c = 1, 1, bytes(npk), n, *range(n)
    out("config", *c, "=>", encode(*c) if n < 16384 else "fail")
    out("collection 1", *c, "=>", frame([encode(*c)]) if 5 + npk + 4 * n < 65536 else "fail")
for i in range(int(sys.argv[2])):
    formats()
    if i % 2 == 0:
        exchange(list(KEM)[i // 2 % 5])
