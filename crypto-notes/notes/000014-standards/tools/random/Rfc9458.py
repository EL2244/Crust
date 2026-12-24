#!/usr/bin/env python3
"""Rfc9458.py SEED COUNT: Oblivious HTTP on random inputs. HPKE, the AEAD algorithms and HMAC are from the packages
pycryptodome and cryptography and from Python, and are composed as the text says."""
import hmac, random, sys
from Crypto.Protocol.DH import key_agreement
from Crypto.PublicKey import ECC
from cryptography.hazmat.primitives import hpke
from cryptography.hazmat.primitives.asymmetric import ec, x25519
from cryptography.hazmat.primitives.ciphers.aead import AESGCM, ChaCha20Poly1305
rng = random.Random(int(sys.argv[1]))  # the Mersenne Twister
x = lambda *s: " ".join("fail" if t is None else "x" + t.hex() for t in s)
some = lambda n=60: rng.randbytes(rng.choice([0, 1, rng.randrange(n)]))
flip = lambda s, a, b: s[:a] + (int.from_bytes(s[a:b]) ^ 1 << rng.randrange(8 * len(s[a:b]))).to_bytes(len(s[a:b])) + s[a:][len(s[a:b]):]
HASH = {1: "sha256", 2: "sha384", 3: "sha512"}
KEM = {16: ("P-256", 1, 32, 65), 17: ("P-384", 2, 48, 97), 18: ("P-521", 3, 66, 133), 32: ("Curve25519", 1, 32, 32),
       33: ("Curve448", 3, 56, 56)}
AEAD = {1: (AESGCM, 16), 2: (AESGCM, 32), 3: (ChaCha20Poly1305, 32)}
STRINGS = [b"message/bhttp ", b"application/dns-message "]

def expand(kdf, prk, info, L):
    out = t = b""
    while len(out) < L:
        t = hmac.digest(prk, t + info + bytes([len(out) // len(prk) + 1]), HASH[kdf])
        out += t
    return out[:L]

extract = lambda kdf, salt, ikm: hmac.digest(salt, ikm, HASH[kdf])
labeled_extract = lambda kdf, suite, salt, label, ikm: extract(kdf, salt, b"HPKE-v1" + suite + label + ikm)
labeled_expand = lambda kdf, suite, prk, label, info, L: expand(kdf, prk, L.to_bytes(2) + b"HPKE-v1" + suite + label + info, L)

def pair(kem):
    """The key, the private key as the runner reads it, and both serialized."""
    curve, _, n, _ = KEM[kem]
    if kem < 32:
        key = ECC.construct(curve=curve, d=(d := rng.randrange(1, int(ECC._curves[curve].order))))
        return key, d, d.to_bytes(n), key.public_key().export_key(format="SEC1")
    key = ECC.construct(curve=curve, seed=(sk := rng.randbytes(n)))
    return key, x(sk), sk, key.public_key().export_key(format="raw")

def schedule(kem, kdf, aead, E, enc, R, pkR, info):
    own, kem_id, suite = KEM[kem][1], b"KEM" + kem.to_bytes(2), b"HPKE" + b"".join(i.to_bytes(2) for i in (kem, kdf, aead))
    dh = key_agreement(static_priv=E, static_pub=R.public_key(), kdf=bytes)
    shared = labeled_expand(own, kem_id, labeled_extract(own, kem_id, b"", b"eae_prk", dh), b"shared_secret", enc + pkR, 16 + 16 * own)
    context = b"\0" + labeled_extract(kdf, suite, b"", b"psk_id_hash", b"") + labeled_extract(kdf, suite, b"", b"info_hash", info)
    secret = labeled_extract(kdf, suite, shared, b"secret", b"")
    return suite, *(labeled_expand(kdf, suite, secret, label, context, n)
                    for label, n in ((b"key", AEAD[aead][1]), (b"base_nonce", 12), (b"exp", 16 + 16 * kdf)))

config = lambda key_id, kem, pk, pairs: bytes([key_id]) + kem.to_bytes(2) + pk + (4 * len(pairs)).to_bytes(2) + \
    b"".join(a.to_bytes(2) + b.to_bytes(2) for a, b in pairs)
listed = lambda pairs: " ".join(map(str, [len(pairs), *sum(pairs, ())]))
shown = lambda key_id, kem, pk, pairs: f"{key_id} {kem} {x(pk)} {listed(pairs)}"
prefixed = lambda l: b"".join(len(s).to_bytes(2) + s for s in l)

def exchange(kem, other):
    kdf, aead, key_id, kind = rng.choice([1, 2, 3]), rng.choice([1, 2, 3]), rng.randrange(256), rng.randrange(3)
    labels = [STRINGS[kind] + s for s in (b"request", b"response")] if kind < 2 else [some(), some()]
    F, (cipher, Nk) = kind if kind < 2 else x(*labels), AEAD[aead]
    (R, r, skR, pkR), (E, _, skE, enc), (_, o, _, _) = pair(kem), pair(kem), pair(other)
    request, response, nonce = some(), some(), rng.randbytes(Nk)
    hdr = bytes([key_id]) + b"".join(i.to_bytes(2) for i in (kem, kdf, aead))
    info = labels[0] + b"\0" + hdr
    suite_id, key, base, exp = schedule(kem, kdf, aead, E, enc, R, pkR, info)
    enc_request, kept = hdr + enc + cipher(key).encrypt(base, request, b""), f"{x(enc, key, base)} 1 {x(exp)}"
    suite, pairs = f"{kem} {F} {kdf} {aead}", [(kdf % 3 + 1, aead), (kdf, aead % 3 + 1), (kdf, aead)]
    client = lambda kem_id=kem, pk=pkR, pairs=pairs, e=skE: f"{suite} {shown(key_id, kem_id, pk, pairs)} {x(request, e)}"
    print(f"encapsulateRequest {client()} => {x(enc_request)} {kept}")
    bad = flip(pkR, -1, None) if kem < 32 else bytes(len(pkR))
    for wrong in client(kem_id=other), client(pairs=pairs[:2]), client(pk=bad), client(e=None):
        print(f"encapsulateRequest {wrong} => fail")
    print(f"Pseudocode.encapsulateRequest {suite} {key_id} {x(pkR, request, skE)} => {x(enc_request)} {kept}")
    print(f"Pseudocode.encapsulateRequest {suite} {key_id} {x(bad, request, skE)} => fail")
    print(f"Pseudocode.decapsulateRequest {suite} {x(skR, enc_request)} => {x(request)} {kept}")
    gateway = lambda id=key_id, pairs=pairs, m=enc_request: \
        f"decapsulateRequest {other} {F} {key_id ^ 1} {o} 1 {kdf} {aead} {kem} {id} {r} {listed(pairs)} {x(m)}"
    print(f"{gateway()} => {x(suite_id, request)} {kept}")
    n = 7 + len(enc)
    # A request under another KEM ID that the gateway's key would open.
    alias = hdr[:1] + other.to_bytes(2) + hdr[3:]
    _, k, b, _ = schedule(kem, kdf, aead, E, enc, R, pkR, labels[0] + b"\0" + alias)
    alias += enc + cipher(k).encrypt(b, request, b"")
    print(f"observe {suite} {x(skR, alias, b'')} => {x(request)} fail")
    for wrong in gateway(id=key_id ^ 2), gateway(pairs=pairs[:2]), gateway(pairs=[]), gateway(m=alias), gateway(m=b""), \
            gateway(m=enc_request[:n - 1]), gateway(m=enc_request[:n]), gateway(m=bytes([key_id ^ 1]) + enc_request[1:]):
        print(wrong, "=> fail")
    for a, b in (0, 1), (1, 3), (3, 5), (5, 7), (7, n - 1), (n, None):
        print(gateway(m=(m := flip(enc_request, a, b))), f"=> fail\nPseudocode.decapsulateRequest {suite} {x(skR, m)} => fail")
    secret = labeled_expand(kdf, suite_id, exp, b"sec", labels[1], Nk)
    prk = extract(kdf, enc + nonce, secret)
    aead_key, aead_nonce = expand(kdf, prk, b"key", Nk), expand(kdf, prk, b"nonce", 12)
    enc_response = nonce + cipher(aead_key).encrypt(aead_nonce, response, b"")
    print(f"derive {suite} {kept} {x(nonce)} => {x(aead_key, aead_nonce)}")
    print(f"encapsulateResponse {suite} {kept} {x(response, nonce)} => {x(enc_response, enc_response)}")
    print(f"encapsulateResponse {suite} {kept} {x(response)} fail => fail fail")
    print(f"decapsulateResponse {suite} {kept} {x(enc_response)} => {x(response)}")
    for wrong in flip(enc_response, 0, Nk), flip(enc_response, Nk, None), enc_response[:Nk - 1], enc_response[:Nk]:
        print(f"decapsulateResponse {suite} {kept} {x(wrong)} => fail")
    if kem != 33:
        names = {16: "P256", 17: "P384", 18: "P521", 32: "X25519"}[kem], "HKDF_" + HASH[kdf].upper(), \
            {1: "AES_128_GCM", 2: "AES_256_GCM", 3: "CHACHA20_POLY1305"}[aead]
        public = x25519.X25519PublicKey.from_public_bytes(pkR) if kem == 32 else ec.EllipticCurvePublicKey.from_encoded_point(
            {16: ec.SECP256R1, 17: ec.SECP384R1, 18: ec.SECP521R1}[kem](), pkR)
        out = hpke.Suite(*(getattr(t, n) for t, n in zip((hpke.KEM, hpke.KDF, hpke.AEAD), names))).encrypt(request, public, info=info)
        print(f"observe {suite} {x(skR, hdr + out, b'')} => {x(request)} fail")
    print(f"encapsulateRequest {kem} {F} {kdf} 65535 {shown(key_id, kem, pkR, [(kdf, 65535)])} {x(request, skE)} => fail")

def formats():
    w = rng.randrange(4)
    for v in rng.randrange(256**w), 256**w - 1, 256**w:
        print(f"encode {w} {v} => {x(v.to_bytes(w) if v < 256**w else None)}")
    def fields(kem, Npk):
        return rng.randrange(256), kem, rng.randbytes(Npk), [(rng.randrange(2**16), rng.randrange(2**16)) for _ in range(rng.randrange(1, 4))]
    c = fields(rng.randrange(2**16), n := rng.randrange(5))
    X = config(*c)
    print(f"KeyConfig.encode {n} {shown(*c)} => {x(X)}\nKeyConfig.decode {n} {x(X)} => {shown(*c)}")
    length = lambda k: X[:3 + n] + k.to_bytes(2) + rng.randbytes(k)
    for wrong in X[:-1], X + b"0", X + bytes(4), X[:-4], X[:rng.randrange(len(X))], length(0), length(2), length(5), length(6):
        print(f"KeyConfig.decode {n} {x(wrong)} => fail")
    l = [some() for _ in range(rng.randrange(4))]
    print(f"prefixed {len(l)} {x(*l)} => {x(prefixed(l))}\nunprefixed {x(prefixed(l))} => {len(l)} {x(*l)}")
    for wrong in b"\0", b"\0\1", b"\1\0" + bytes(255):
        print(f"unprefixed {x(prefixed(l) + wrong)} => fail")
    known = [fields(k, KEM[k][3]) for k in rng.choices(list(KEM), k=rng.randrange(1, 4))]
    print(f"encodeKeys {len(known)}", *(f"{len(c[2])} {shown(*c)}" for c in known), "=>", x(prefixed(config(*c) for c in known)))
    mixed = [config(*c) for c in known]
    mixed.insert(rng.randrange(len(mixed) + 1), rng.randbytes(1) + b"\xff\x10" + some())
    print(f"decodeKeys {x(prefixed(mixed))} => {len(known)}", *(shown(*c) for c in known))
    for wrong in prefixed(mixed)[:-1], prefixed(mixed + [b"\0\xff"]), prefixed(mixed + [config(*known[0]) + b"0"]), \
            prefixed([config(*known[0])[:-4]] + mixed), config(1, *known[0][1:]):
        print(f"decodeKeys {x(wrong)} => fail")
    X = rng.randbytes(7 + n) + some()
    print(f"parse {n} {x(X)} => {X[0]}", *(int.from_bytes(X[i:i + 2]) for i in (1, 3, 5)), x(X[7:7 + n], X[7 + n:]))
    print(f"parse {n} {x(X[:rng.randrange(7 + n)])} => fail")

def limits():
    """X25519, SHA-256 and nonces of 12 bytes, where the key schedule needs 32 bytes of salt and 94 of info."""
    request, response, Nk = some(), rng.randbytes(rng.randrange(80, 99)), rng.choice([5, 16, 200])
    fits = [32 + max(12, Nk), max(34 + len(request), Nk), 22 + len(response)]
    print(f"Admits 32 1 1 {x(request, response)}", *fits, Nk, "=> 1")
    for i in range(3):
        print(f"Admits 32 1 1 {x(request, response)}", *(v - (i == j) for j, v in enumerate(fits)), Nk, "=> 0")

print("encodeKeys 0 => fail\ndecodeKeys x => fail\ndecodeKeys x0003000000 => 0")
for n in 2**16 - 1, 2**16:
    print(f"prefixed 1 {x(bytes(n))} => {x(prefixed([bytes(n)]) if n < 2**16 else None)}")
    print(f"encodeKeys 1 {n - 9} {shown(1, 2, bytes(n - 9), [(3, 4)])} =>",
          x(prefixed([config(1, 2, bytes(n - 9), [(3, 4)])]) if n < 2**16 else None))
for i in range(int(sys.argv[2])):
    if i % 2 == 0:
        exchange(*([32, 16, 33, 17, 18] * 2)[i // 2 % 5:][:2])
    formats()
    limits()
