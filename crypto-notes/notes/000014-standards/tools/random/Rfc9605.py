#!/usr/bin/env python3
"""Rfc9605.py SEED COUNT: SFrame on random inputs. AES, HMAC and HKDF are from the package cryptography and from Python,
and are composed as the text says."""
import hashlib, hmac, random, sys
from cryptography.hazmat.primitives import hashes
from cryptography.hazmat.primitives.ciphers import Cipher, algorithms, modes
from cryptography.hazmat.primitives.ciphers.aead import AESGCM
from cryptography.hazmat.primitives.kdf.hkdf import HKDF, HKDFExpand
rng = random.Random(int(sys.argv[1]))  # the Mersenne Twister
x = lambda *s: " ".join("fail" if t is None else "x" + t.hex() for t in s)
some = lambda n=70: rng.randbytes(rng.choice([0, 1, 15, 16, 17, rng.randrange(n)]))
flip = lambda s: (int.from_bytes(s) ^ 1 << rng.randrange(8 * len(s))).to_bytes(len(s))
word = lambda: rng.choice([rng.randrange(9), 255, 256, 2**64 - 1, rng.randrange(2**rng.randrange(1, 65))])
SUITES = {1: ("sha256", 48, 10), 2: ("sha256", 48, 8), 3: ("sha256", 48, 4), 4: ("sha256", 16, 16), 5: ("sha512", 32, 16)}

def hkdf(suite, key, label, n):
    return HKDF({"sha256": hashes.SHA256, "sha512": hashes.SHA512}[SUITES[suite][0]](), n, b"", label).derive(key)

def derive(suite, kid, key):
    end = kid.to_bytes(8) + suite.to_bytes(2)
    return hkdf(suite, key, b"SFrame 1.0 Secret key " + end, SUITES[suite][1]), \
        hkdf(suite, key, b"SFrame 1.0 Secret salt " + end, 12)

def exporter(H, secret, label, context, n):
    """MLS-Exporter of RFC 9420, for strings of fewer than 64 bytes."""
    expand = lambda prk, label, context, n: HKDFExpand(H(), n, n.to_bytes(2) + bytes([8 + len(label)]) + b"MLS 1.0 " + label +
                                                       bytes([len(context)]) + context).derive(prk)
    return expand(expand(secret, label, b"", H.digest_size), b"exported", hashlib.new(H.name, context).digest(), n)

def ctr_mode(key, counter, s):
    return Cipher(algorithms.AES(key), modes.CTR(counter)).encryptor().update(s)

def compound(H, Nka, Nt, key, nonce, aad, pt):
    ct = ctr_mode(key[:Nka], nonce + bytes(4), pt)
    data = b"".join(n.to_bytes(8) for n in (len(aad), len(ct), Nt)) + nonce + aad + ct
    return ct + hmac.digest(key[Nka:], data, H)[:Nt]

def seal(suite, key, nonce, aad, pt):
    return compound("sha256", 16, SUITES[suite][2], key, nonce, aad, pt) if suite < 4 else AESGCM(key).encrypt(nonce, pt, aad)

def header(ctr, kid, longer=(0, 0)):
    """With longer, the values are given more bytes than they require."""
    config, rest = 0, b""
    for v, more in zip((kid, ctr), longer):
        n = 0 if v < 8 and not more else min(8, (v.bit_length() + 7) // 8 + more)
        config, rest = 16 * config + (8 + n - 1 if n else v), rest + (v.to_bytes(n) if n else b"")
    return bytes([config]) + rest

def encrypt(suite, key, salt, ctr, kid, metadata, pt, longer=(0, 0)):
    h = header(ctr, kid, longer)
    return h + seal(suite, key, (int.from_bytes(salt) ^ ctr).to_bytes(12), h + metadata, pt)

def frames(suite):
    ctr, kid, base, metadata, pt = word(), word(), some(200), some(), some()
    key, salt = derive(suite, kid, base)
    print(f"derive_key_salt {suite} {kid} {x(base)} => {x(key, salt)}")
    print(f"ratchet {suite} {x(base)} => {x(hkdf(suite, base, b'SFrame 1.0 Ratchet', 64 if suite == 5 else 32))}")
    for mls, H in (1, hashes.SHA256), (7, hashes.SHA384):
        secret = rng.randbytes(H.digest_size)
        print(f"MLS.base_key {mls} {suite} {x(secret)} => {x(exporter(H, secret, b'SFrame 1.0 Base Key', b'', len(key)))}")
    E, kept, introduced = rng.randrange(4), {}, [(rng.randrange(30), some(20)) for _ in range(rng.randrange(9))]
    for e, k in introduced:
        kept.pop(e % 2**E, None)
        kept[e % 2**E] = e, k
    chosen = kept.get(kid % 2**E)
    print(f"MLS.Epochs {suite} {E} {len(introduced)}", *(f"{e} {x(k)}" for e, k in introduced), kid, "=>",
          *(e for e, _ in reversed(kept.values())), f"{chosen[0]} {x(chosen[1])}" if chosen else "fail")
    store, ct, h = f"{suite} {kid} {x(key, salt)}", encrypt(suite, key, salt, ctr, kid, metadata, pt), header(ctr, kid)
    print(f"encrypt {store} {ctr} {kid} {x(metadata, pt)} => {x(ct)}\nencrypt {store} {ctr} {kid ^ 1} {x(metadata, pt)} => fail")
    print(f"decrypt {store} {x(metadata, ct)} => {x(pt)}\ndecrypt {suite} {kid ^ 1} {x(key, salt, metadata, ct)} => fail")
    for m, c in (metadata + b"0", ct), (metadata, flip(ct)), (metadata, ct[:-1]), (metadata, h + ct[-3:]), (metadata, h[:-1]):
        print(f"decrypt {store} {x(m, c)} => fail")
    for longer in (0, 0), (1, 0), (0, 1), (2, 7):
        h = header(ctr, kid, longer)
        print(f"parse_ciphertext {x(h + pt)} => {kid} {ctr} {x(h, pt)}\nparse_ciphertext {x(h[:-1])} => fail")
        print(f"decrypt {store} {x(metadata, encrypt(suite, key, salt, ctr, kid, metadata, pt, longer))} => {x(pt)}")
    nonce = rng.randbytes(12)
    c = seal(suite, key, nonce, metadata, pt)
    print(f"AEAD.Encrypt {suite} {x(key, nonce, metadata, pt)} => {x(c)}\nAEAD.Decrypt {suite} {x(key, nonce, metadata, c)} => {x(pt)}")
    print(f"AEAD.Decrypt {suite} {x(key, flip(nonce), metadata, c)} => fail")
    # Three keys: for encryption from the start, for encryption near the last CTR, and for decryption.
    kids, bases = [kid, kid ^ 1, kid ^ 2], [base, some(), some()]
    client = f"{suite} 3 {kids[0]} {x(bases[0])} x {kids[1]} {x(bases[1])} {2**64 - 2} {kids[2]} {x(bases[2])} fail"
    turns, out, count = [], [], [0, 2**64 - 2]
    for i in 0, 1, 0, 2, 1, 3, 1, 0, 1:
        k, m, p = kid ^ i, some(), some()
        turns.append(f"{k} {x(m, p)}")
        out.append(encrypt(suite, *derive(suite, k, bases[i]), count[i], k, m, p) if i < 2 and count[i] < 2**64 else None)
        count[i % 2] += out[-1] is not None
    print("Client.encrypt", client, *turns, "=>", x(*out))
    for k, b in zip(kids + [kid ^ 3], bases + [base]):
        print(f"Client.decrypt {client} {x(metadata, encrypt(suite, *derive(suite, k, b), ctr, k, metadata, pt))} =>",
              x(pt if k == kids[2] else None))

def parts():
    v, n, s = word(), rng.randrange(10), some()
    for w in v, 256**n - 1, 256**n:
        print(f"encode_big_endian {w} {n} => {x(w.to_bytes(n) if w < 256**n else None)}")
    print(f"minimum {v | 1} => {((v | 1).bit_length() + 7) // 8}\nencode_sframe_header {v} {n} => {x(header(v, n))}")
    for n in 0, n, len(s), len(s) + 1:
        print(f"truncate {x(s)} {n} => {x(s[:n] if n <= len(s) else None)}")
        print(f"split_ct {x(s)} {n} =>", x(s[:len(s) - n], s[len(s) - n:]) if n <= len(s) else "fail")
    # The counter wraps in its last four bytes.
    key, nonce, s = rng.randbytes(16), rng.randbytes(11) + b"\xff", some()
    print(f"AES-CTR {x(key, nonce + bytes(4), s)} => {x(*[ctr_mode(key, nonce + bytes(4), s)] * 2)}")
    wrap = ctr_mode(key, nonce + b"\xff" * 4, s[:16]) + ctr_mode(key, nonce + bytes(4), s[16:])
    print(f"AES-CTR {x(key, nonce + bytes([255] * 4), s)} => {x(wrap, wrap)}")
    key, nonce, aad, pt, Nt = rng.randbytes(96), rng.randbytes(12), some() + bytes(40), some(), rng.choice([0, 1, 33, 64])
    size, ct = 128 + 36 + len(aad) + len(pt), compound("sha512", 32, Nt, key, nonce, aad, pt)
    print(f"Compound {size + 1} {Nt} {x(key, nonce, aad, pt, ct)} => {x(ct, pt)}")
    print(f"Compound {size} {Nt} {x(key, nonce, aad, pt, ct)} => fail fail")
    print(f"Compound {2**64} 65 {x(key, nonce, aad, pt, ct + bytes(65))} => fail fail")

def identifiers():
    R = rng.choice([0, 1, 63, 64, 65, rng.randrange(65)])
    for g in 0, rng.randrange(2**max(64 - R, 0)), 2**max(64 - R, 0) - 1, 2**max(64 - R, 0):
        step = rng.randrange(2**70)
        print(f"SenderKeys.KID {R} {g} {step} =>", g * 2**R + step % 2**R if R <= 64 and g < 2**(64 - R) else "fail")
    k = rng.randrange(40)
    for n in 0, 1, 2, 2**k - 1, 2**k, 2**k + 1:
        print(f"MLS.S {n} => {max(n - 1, 0).bit_length()}")
    S = rng.randrange(65)
    for E in 0, rng.randrange(65 - S), 64 - S, 65 - S:
        C, epoch = max(64 - S - E, 0), rng.randrange(2**70)
        for c, i in (0, 0), (rng.randrange(2**C), rng.randrange(2**S)), (2**C - 1, 2**S - 1), (2**C, 0), (0, 2**S):
            ok = S + E <= 64 and c < 2**C and i < 2**S
            print(f"MLS.KID {S} {E} {c} {i} {epoch} =>", (c * 2**S + i) * 2**E + epoch % 2**E if ok else "fail")

small, large, huge = f"64 32 {2**61}", f"128 64 {2**125}", f"{2**64} {2**64} {2**66}"
for H, Nt, aad, ct, ok in (small, 32, 2**61 - 101, 0, 1), (small, 32, 2**61 - 100, 0, 0), (small, 32, 1, 2**61 - 102, 1), \
        (small, 32, 1, 2**61 - 101, 0), (small, 33, 0, 0, 0), (large, 64, 2**64 - 1, 2**64 - 1, 1), (large, 1, 2**64, 0, 0), \
        (large, 1, 0, 2**64, 0), (huge, 2**64 - 1, 0, 0, 1), (huge, 2**64, 0, 0, 0):
    print(f"TagLengths {H} {Nt} {aad} {ct} => {ok}")
print(f"Length {2**36} => 1\nLength {2**36 + 1} => 0")
for top, Nk, Nn, ok in (40, 510, 8, 1), (40, 0, 510, 1), (39, 1, 8, 0), (40, 511, 8, 0), (40, 1, 511, 0), (40, 1, 7, 0):
    print(f"sizes 3 2 {top} {Nk} {Nn} => {2 if ok else 'fail'}")
for i in range(int(sys.argv[2])):
    frames(i % 5 + 1)
    parts()
    identifiers()
