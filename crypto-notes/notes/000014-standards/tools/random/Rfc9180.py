#!/usr/bin/env python3
"""Rfc9180.py SEED COUNT: HPKE on random inputs from the packages pycryptodome and cryptography. Where they take no
chosen input (key derivation, the parts of the key schedule, small curves), HMAC from Python is composed as the text says."""
import hmac, random, sys
from Crypto.Protocol import HPKE
from Crypto.Protocol.DH import key_agreement
from Crypto.PublicKey import ECC
from cryptography.hazmat.primitives import hpke
from cryptography.hazmat.primitives.asymmetric import ec, x25519
from cryptography.hazmat.primitives.ciphers.aead import AESGCM, ChaCha20Poly1305
rng = random.Random(int(sys.argv[1]))  # Python's Mersenne Twister
x = lambda *s: " ".join("x" + t.hex() for t in s)
some = lambda n=40: rng.randbytes(rng.choice([0, 1, rng.randrange(n)]))
flip = lambda s: (int.from_bytes(s) ^ 1 << rng.randrange(8 * len(s))).to_bytes(len(s))
HASH = {1: "sha256", 2: "sha384", 3: "sha512"}
KEM = {16: ("P-256", 1, 32), 17: ("P-384", 2, 48), 18: ("P-521", 3, 66), 32: ("Curve25519", 1, 32), 33: ("Curve448", 3, 56)}
SIZES = {1: (16, 12), 2: (32, 12), 3: (32, 12), 65535: (0, 0)}

def extract(kdf, suite, salt, label, ikm):
    return hmac.digest(salt, b"HPKE-v1" + suite + label + ikm, HASH[kdf])

def expand(kdf, suite, prk, label, info, L):
    out = t = b""
    while len(out) < L:
        t = hmac.digest(prk, t + L.to_bytes(2) + b"HPKE-v1" + suite + label + info + bytes([len(out) // len(prk) + 1]), HASH[kdf])
        out += t
    return out[:L]

def sample(kdf, suite, order, Nsk, bitmask, prk, start=0):
    masked = (expand(kdf, suite, prk, b"candidate", bytes([c]), Nsk) for c in range(start, 256))
    return next((k for b in masked if 0 < (k := int.from_bytes(bytes([b[0] & bitmask]) + b[1:])) < order), None)

def pair(kem, ikm):
    """The key, the private key as the runner reads it, and both serialized."""
    curve, kdf, n = KEM[kem]
    suite = b"KEM" + kem.to_bytes(2)
    prk = extract(kdf, suite, b"", b"dkp_prk", ikm)
    if kem < 32:
        d = sample(kdf, suite, int(ECC._curves[curve].order), n, 1 if kem == 18 else 255, prk)
        key = ECC.construct(curve=curve, d=d)
        return key, d, d.to_bytes(n), key.public_key().export_key(format="SEC1")
    sk = expand(kdf, suite, prk, b"sk", b"", n)
    key = ECC.construct(curve=curve, seed=sk)
    return key, x(sk), sk, key.public_key().export_key(format="raw")

def modes(kem):
    curve, kdf, n = KEM[kem]
    mode, aead, info = rng.randrange(4), rng.choice([1, 2, 3]), some()
    ikm = some(80), some(80), rng.randbytes(n)
    (R, r, skR, pkR), (S, s, skS, pkS), (E, e, skE, pkE) = (pair(kem, i) for i in ikm)
    print(f"DeriveKeyPair {kem} {x(ikm[0])} => {r} {x(pkR)}\npk {kem} {s} => {x(pkS)}")
    print(f"DH {kem} {r} {x(pkS)} => {x(key_agreement(static_priv=R, static_pub=S.public_key(), kdf=bytes))}")
    psk, psk_id = (rng.randbytes(rng.randrange(32, 70)), rng.randbytes(rng.randrange(1, 9))) if mode % 2 else (b"", b"")
    common = dict(aead_id=HPKE.AEAD(aead), info=info, psk=(psk_id, psk) if psk else None)
    sender = HPKE.new(receiver_key=R.public_key(), sender_key=S if mode > 1 else None, **common)
    messages = [(some(), some()) for _ in range(3)]
    (a, c), *rest = [(aad, sender.seal(pt, aad)) for aad, pt in messages]
    suite = f"{kem} {kdf} {aead} {mode}"
    setup = lambda enc=sender.enc, info=info, psk=psk, pkS=pkS: f"{suite} {x(enc, skR, info, psk, psk_id, pkS)}"
    # A message that is refused leaves the sequence number as it was.
    print(f"Opens {setup()} {x(*rest[0], a, c, a, c, *rest[0], flip(rest[1][1]), rest[1][1], *rest[1])} =>",
          "fail", x(messages[0][1]), "fail", x(messages[1][1]), "fail", x(messages[2][1]))
    for wrong in setup(info=info + b"0"), setup(enc=flip(sender.enc)), setup(enc=sender.enc[1:]), setup(psk=psk + b"0"):
        print(f"Open {wrong} {x(a, c)} =>", x(messages[0][1]) if wrong == setup(psk=b"0") else "fail")
    print(f"Open {setup(pkS=pkE)} {x(a, c)} =>", "fail" if mode > 1 else x(messages[0][1]))
    receiver = HPKE.new(receiver_key=R, enc=pkE, sender_key=S.public_key() if mode > 1 else None, **common)
    context, L = some(), rng.randrange(1, 200)
    sending = lambda pkR=pkR, last=x(ikm[2]): f"{suite} {x(pkR, info, psk, psk_id, skS)} {last} {x(context)} {L}"
    print(f"SendExport {sending()} => {x(pkE, receiver.export(context, L))}")
    print(f"SendExport {sending(last='fail')} => fail\nSendExport {sending(pkR + b'0')} => fail")
    print(f"ReceiveExport {setup(pkE)} {x(context)} {L} => {x(receiver.export(context, L))}")
    bad = pkR[:-1] + bytes([pkR[-1] ^ 1]) if kem < 32 else rng.choice([0, 1]).to_bytes(n, "little")
    for line in f"Encap {kem} {x(bad, ikm[2])}", f"Decap {kem} {x(bad)} {r}", f"AuthEncap {kem} {x(bad)} {s} {x(ikm[2])}", \
            f"AuthDecap {kem} {x(bad)} {r} {x(pkS)}", f"AuthDecap {kem} {x(pkE)} {r} {x(bad)}", f"GenerateKeyPair {kem} fail":
        print(line, "=> fail")
    if kem < 32:
        order = int(ECC._curves[curve].order)
        for k in 0, 1, order - 1, order, order + 1, rng.randrange(256**n):
            print(f"SerializePrivateKey {kem} {k} => {x((k % order).to_bytes(n))}")
            print(f"DeserializePrivateKey {kem} {x(k.to_bytes(n))} => {k if 0 < k < order else 'fail'}")
        for k in 0, order:
            print(f"pk {kem} {k} => fail\nDH {kem} {k} {x(pkS)} => fail\nAuthEncap {kem} {x(pkR)} {k} {x(ikm[2])} => fail")
        print(f"DH {kem} {r} {x(S.public_key().export_key(format='SEC1', compress=True))} => fail")
    else:
        for k in skE, bytes(n), b"\xff" * n:
            k0 = int.from_bytes(k, "little")
            clamped = (2**254 + k0 % 2**254 // 8 * 8 if n == 32 else 2**447 + k0 % 2**447 // 4 * 4).to_bytes(n, "little")
            print(f"SerializePrivateKey {kem} {x(k)} => {x(clamped)}\nDeserializePrivateKey {kem} {x(k)} => {x(clamped)}")
        print(f"GenerateKeyPair {kem} {x(ikm[2])} =>",
              x((int.from_bytes(skE, "little") & ~(7 | 1 << 255) | 1 << 254 if n == 32 else
                 int.from_bytes(skE, "little") & ~3 | 1 << 447).to_bytes(n, "little"), pkE))
    if kem != 33:  # any KDF with any KEM
        kdf = rng.choice([1, 2, 3])
        names = {16: "P256", 17: "P384", 18: "P521", 32: "X25519"}[kem], "HKDF_" + HASH[kdf].upper(), \
            {1: "AES_128_GCM", 2: "AES_256_GCM", 3: "CHACHA20_POLY1305"}[aead]
        public = x25519.X25519PublicKey.from_public_bytes(pkR) if kem == 32 else ec.EllipticCurvePublicKey.from_encoded_point(
            {16: ec.SECP256R1, 17: ec.SECP384R1, 18: ec.SECP521R1}[kem](), pkR)
        suite = hpke.Suite(*(getattr(t, name) for t, name in zip((hpke.KEM, hpke.KDF, hpke.AEAD), names)))
        pt = some()
        out = suite.encrypt(pt, public, info=info)
        print(f"Open {kem} {kdf} {aead} 0 {x(out[:len(pkR)], skR, info)} x x x x {x(out[len(pkR):])} => {x(pt)}")

def schedule():
    kem, kdf, aead = rng.choice(list(KEM)), rng.choice(list(HASH)), rng.choice(list(SIZES))
    Nh, (Nk, Nn), Nsecret = 16 + 16 * kdf, SIZES[aead], 16 + 16 * KEM[kem][1]
    suite_id = b"HPKE" + kem.to_bytes(2) + kdf.to_bytes(2) + aead.to_bytes(2)
    suite, prk, label, s, t = f"{kem} {kdf} {aead}", rng.randbytes(Nh), some(), some(), some(200)
    print(f"suite_id {suite} => {x(suite_id)}")
    print(f"LabeledExtract {kdf} {x(s, t, label, prk)} => {x(extract(kdf, s, t, label, prk))}")
    for L in 0, rng.randrange(600), 255 * Nh + 1:
        print(f"LabeledExpand {kdf} {x(s, prk, label, t)} {L} =>", x(expand(kdf, s, prk, label, t, L)) if L < 600 else "fail")
    kem_id, own, dh, context = b"KEM" + kem.to_bytes(2), KEM[kem][1], some(2 * 32 + 1), some(3 * 32 + 1)
    print(f"ExtractAndExpand {kem} {x(dh, context)} =>",
          x(expand(own, kem_id, extract(own, kem_id, b"", b"eae_prk", dh), b"shared_secret", context, Nsecret)))
    for mode in range(5):
        for psk, psk_id in (b"", b""), (b"", b"1"), (b"2", b""), (b"3", b"4"):
            ok = bool(psk) == bool(psk_id) and (mode == 4 or bool(psk) == mode % 2)
            print(f"VerifyPSKInputs {mode} {x(psk, psk_id)} =>", "" if ok else "fail")
    mode, shared, psk, psk_id = rng.randrange(4), rng.randbytes(Nsecret), some(), some()
    context = bytes([mode]) + extract(kdf, suite_id, b"", b"psk_id_hash", psk_id) + extract(kdf, suite_id, b"", b"info_hash", t)
    secret = extract(kdf, suite_id, shared, b"secret", psk)
    key, nonce, exp = (expand(kdf, suite_id, secret, l, context, n) for l, n in ((b"key", Nk), (b"base_nonce", Nn), (b"exp", Nh)))
    print(f"KeySchedule {suite} {mode} {x(shared, t, psk, psk_id)} =>",
          f"{x(key, nonce)} 0 {x(exp)}" if bool(psk) == bool(psk_id) == mode % 2 else "fail")
    at = lambda seq: f"{x(key, nonce)} {seq} {x(exp)}"
    print(f"response {suite} {at(0)} =>", x(*(expand(kdf, suite_id, exp, b"sec", b"response " + l, n)
                                              for l, n in ((b"key", Nk), (b"nonce", Nn)))))
    print(f"Export {suite} {at(0)} {x(s)} {255 * Nh + 1} => fail")
    last = 256**Nn - 1
    for seq in {0, rng.randrange(last + 1), max(last - 1, 0), last}:
        print(f"IncrementSeq {suite} {at(seq)} =>", at(seq + 1) if seq < last else "fail")
        print(f"ComputeNonce {suite} {at(0)} {seq} => {x((int.from_bytes(nonce) ^ seq).to_bytes(Nn))}")
    print(f"ContextS.Seal {suite} {at(last)} {x(s, t)} => fail\nContextR.Open {suite} {at(0)} {x(s, t[:15])} => fail")
    if Nn:  # the last message, and a valid one after it
        cipher = (ChaCha20Poly1305 if aead == 3 else AESGCM)(key)
        ct = [cipher.encrypt((int.from_bytes(nonce) ^ seq).to_bytes(Nn), t, s) for seq in (last - 1, last)]
        print(f"ContextS.Seal {suite} {at(last - 1)} {x(s, t, s, t)} => {x(ct[0])} fail")
        print(f"ContextR.Open {suite} {at(last - 1)} {x(s, ct[0], s, ct[1])} => {x(t)} fail")
    w = rng.randrange(4)
    for n in rng.randrange(256**w), 256**w - 1, 256**w:
        print(f"I2OSP {n} {w} =>", x(n.to_bytes(w)) if n < 256**w else "fail")

def add(p, a, P, Q):
    if not P or not Q:
        return P or Q
    if P[0] == Q[0] and (P[1] + Q[1]) % p == 0:
        return None
    l = (3 * P[0]**2 + a) * pow(2 * P[1], -1, p) if P == Q else (Q[1] - P[1]) * pow(Q[0] - P[0], -1, p)
    return (u := (l * l - P[0] - Q[0]) % p), (l * (P[0] - u) - P[1]) % p

def small():
    """A curve with few points, on which candidates are often rejected."""
    p = rng.choice([11, 101, 251, 257, 521])
    while True:
        a, G = rng.randrange(p), (rng.randrange(p), rng.randrange(1, p))
        b = (G[1]**2 - G[0]**3 - a * G[0]) % p
        if (4 * a**3 + 27 * b * b) % p:
            break
    multiples = [None, G]
    while multiples[-1]:
        multiples.append(add(p, a, multiples[-1], G))
    n, size = len(multiples) - 1, lambda q: ((q - 1).bit_length() + 7) // 8
    curve, kdf, suite, ikm = f"{p} {a} {b} {G[0]} {G[1]} {n} 1", rng.choice([1, 2, 3]), rng.randbytes(5), some()
    prk = extract(kdf, suite, b"", b"dkp_prk", ikm)
    for bitmask in 0, 1, 255, rng.randrange(256):
        k = sample(kdf, suite, n, size(n), bitmask, prk)
        print(f"NIST.DeriveKeyPair {curve} {kdf} {x(suite)} {bitmask} {x(ikm)} =>",
              f"{k} x04{x(*(c.to_bytes(size(p)) for c in multiples[k])).replace('x', '').replace(' ', '')}" if k else "fail")
    for order, start in (n, rng.randrange(257)), (2**16, 255), (2**16, 256):
        print(f"rejectionSampling {kdf} {x(suite)} {order} 2 255 {x(prk)} 0 {start} =>",
              sample(kdf, suite, order, 2, 255, prk, start) or "fail")
    for sk in n - 1, n:
        print(f"rejectionSampling {kdf} {x(suite)} {n} 2 255 {x(prk)} {sk} 256 =>", sk if sk < n else "fail")
    k, j = rng.randrange(2 * n), rng.randrange(1, n)
    (u, v), R = multiples[j], multiples[j * k % n]
    print(f"NIST.DH {curve} {k} {u} {v} =>", x(R[0].to_bytes(size(p))) if R else "fail")
    if ((v + 1)**2 - v * v) % p:
        print(f"NIST.DH {curve} 1 {u} {(v + 1) % p} => fail")

for i in range(int(sys.argv[2])):
    if i % 2 == 0:
        modes(list(KEM)[i // 2 % 5])
    schedule()
    small()
