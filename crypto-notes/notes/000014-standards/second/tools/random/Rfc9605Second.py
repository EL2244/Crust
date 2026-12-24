#!/usr/bin/env python3
"""Rfc9605Second.py SEED COUNT: random inputs, on AES, HMAC and HKDF of the package cryptography.
Random choices come from Python's Mersenne Twister."""
import hashlib, hmac, random, sys
from cryptography.hazmat.primitives import hashes
from cryptography.hazmat.primitives.ciphers import Cipher, algorithms, modes
from cryptography.hazmat.primitives.ciphers.aead import AESGCM
from cryptography.hazmat.primitives.kdf.hkdf import HKDF, HKDFExpand
rng = random.Random(int(sys.argv[1]))
out = lambda *words: print(*("x" + w.hex() if isinstance(w, bytes) else w for w in words))
some = lambda n=40: rng.randbytes(rng.choice([0, 1, rng.randrange(n)]))
flip = lambda s, a=0: (lambda i: s[:i] + bytes([s[i] ^ 1 << rng.randrange(8)]) + s[i + 1:])(rng.randrange(a, len(s)))
value = lambda: rng.randrange(2 ** rng.choice([3, 4, 8, 9, rng.randrange(65), 64]))
SUITE = {1: (48, 10), 2: (48, 8), 3: (48, 4), 4: (16, 16), 5: (32, 16)}
derive = lambda s, base, label, n: HKDF(hashes.SHA512() if s == 5 else hashes.SHA256(), n, b"", label).derive(base)

def header(kid, ctr, k, c):
    """With k and c bytes after the config byte."""
    half = lambda v, n: 7 + n if n else v
    return bytes([half(kid, k) << 4 | half(ctr, c)]) + kid.to_bytes(8)[8 - k:] + ctr.to_bytes(8)[8 - c:]
least = lambda v: (v.bit_length() + 7) // 8 if v > 7 else 0

def seal(s, key, nonce, aad, pt):
    if s > 3:
        return AESGCM(key).encrypt(nonce, pt, aad)
    ct, Nt = Cipher(algorithms.AES(key[:16]), modes.CTR(nonce + bytes(4))).encryptor().update(pt), SUITE[s][1]
    return ct + hmac.digest(key[16:], b"".join(n.to_bytes(8) for n in (len(aad), len(ct), Nt)) + nonce + aad + ct, "sha256")[:Nt]

def protect(s, base, kid, ctr, metadata, pt, H=None):
    key, salt = (derive(s, base, b"SFrame 1.0 Secret " + w + kid.to_bytes(8) + s.to_bytes(2), n)
                 for w, n in ((b"key ", SUITE[s][0]), (b"salt ", 12)))
    H = H or header(kid, ctr, least(kid), least(ctr))
    return H + seal(s, key, bytes(a ^ b for a, b in zip(salt, ctr.to_bytes(12))), H + metadata, pt)

for _ in range(int(sys.argv[2])):
    s, kid, ctr, base, metadata, pt = rng.randrange(1, 6), value(), value(), some(), some(), some(99)
    k, c = (rng.choice([least(v), rng.randrange(least(v), 9)]) for v in (kid, ctr))
    H, minimal = header(kid, ctr, k, c), (k, c) == (least(kid), least(ctr))
    out("encode", kid, ctr, "=>", header(kid, ctr, least(kid), least(ctr)))
    out("split", H + pt, "=>", kid, ctr, f"b{int(minimal)}", H, pt), out("split", H[:-1], "=> fail")
    key, nonce, Nt = rng.randbytes(SUITE[s][0]), rng.randbytes(12), SUITE[s][1]
    ct = seal(s, key, nonce, metadata, pt)
    out("Encrypt", s, key, nonce, metadata, pt, "=>", ct), out("Decrypt", s, key, nonce, metadata, ct, "=>", pt)
    for bad in (flip(key), nonce, metadata, ct), (key, flip(nonce), metadata, ct), (key, nonce, metadata + b"0", ct), \
            (key, nonce, metadata, flip(ct)), (key, nonce, metadata, ct[:Nt - 1]), (key, nonce, metadata, ct[1:]):
        if s > 3 or bad[0][16:] != key[16:] or bad[0] == key:  # the tag does not depend on enc_key
            out("Decrypt", s, *bad, "=> fail")
    X, Y = protect(s, base, kid, ctr, metadata, pt), protect(s, base, kid, ctr, metadata, pt, H)
    out("encrypt", s, base, kid, ctr, metadata, pt, "=>", X)
    out("client", s, 9, 3, metadata, X, 2, kid, b"", b"", 0, kid, base, 3, metadata, X, 1, kid, base, 2, kid, b"", b"",
        3, metadata, Y, 4, metadata, Y, 3, metadata, flip(X, len(X) - Nt), "=> fail 0", kid, "fail 0 fail 0", kid, "fail 0",
        pt, *([pt] if minimal else ["fail", 1]), "fail 1")
    out("client", s, 6, 0, kid, base, 0, kid ^ 1, pt, *[w for i in (0, 1, 0, 0) for w in (2, kid ^ i, metadata, pt)], "=>",
        *(protect(s, b, kid ^ i, n, metadata, pt) for b, i, n in ((base, 0, 0), (pt, 1, 0), (base, 0, 1), (base, 0, 2))))
    out("client", s, 3, 5, kid, base, 2**64 - 1, *(2, kid, metadata, pt) * 2, "=>",
        protect(s, base, kid, 2**64 - 1, metadata, pt), "fail 1")
    steps, next = rng.randrange(4), base
    for _ in range(steps):
        next = derive(s, next, b"SFrame 1.0 Ratchet", 64 if s == 5 else 32)
    out("ratcheted", s, base, steps, "=>", next)
    R, step = rng.randrange(65), value()
    generation = rng.randrange(2 ** (64 - R))
    out("senderKID", R, generation, step, "=>", (generation << R) + step % (1 << R))
    size = value()
    S = min(S for S in range(65) if size <= 1 << S)
    E = rng.randrange(65 - S)
    context, index = rng.randrange(2 ** (64 - S - E)), rng.randrange(2 ** S)
    out("indexBits", size, "=>", S)
    out("mlsKID", S, E, context, index, step, "=>", (context << S + E) + (index << E) + step % (1 << E))
    E, epochs = rng.randrange(4), sorted(rng.sample(range(30), rng.randrange(6)))
    out("epochs", E, len(epochs), *epochs, kid, "=>", max((e for e in epochs if (e - kid) % 2**E == 0), default="fail"))
    expand = lambda prk, label, context, n: HKDFExpand(hashes.SHA256(), n, n.to_bytes(2) + bytes([8 + len(label)]) +
        b"MLS 1.0 " + label + bytes([len(context)]) + context).derive(prk)
    secret = rng.randbytes(32)
    out("mlsBaseKey 1", s, secret, "=>", expand(expand(secret, b"SFrame 1.0 Base Key", b"", 32), b"exported",
        hashlib.sha256().digest(), SUITE[s][0]))
    j = rng.choice([rng.randrange(2**32), rng.randrange(2**40)])
    out("counterBlock", nonce, j, "=>", (((int.from_bytes(nonce) << 32) + j) % 2**128).to_bytes(16), nonce + (j % 2**32).to_bytes(4))
