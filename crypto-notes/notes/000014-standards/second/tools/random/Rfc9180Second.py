#!/usr/bin/env python3
"""Rfc9180Second.py SEED COUNT: messages sealed by the HPKE of pycryptodome and of cryptography, and the component
functions from Python's integers, hmac and the curves of cryptography. The inputs come from Python's Mersenne
Twister, and the ephemeral keys from the two packages."""
import hmac, random, sys
from Crypto.Protocol import HPKE
from Crypto.PublicKey import ECC
from cryptography.hazmat.primitives import hpke, serialization
from cryptography.hazmat.primitives.asymmetric import ec, x25519, x448
from cryptography.hazmat.primitives.kdf.hkdf import HKDFExpand
from cryptography.hazmat.primitives.hashes import SHA256, SHA384, SHA512
rng = random.Random(int(sys.argv[1]))  # Python's Mersenne Twister
out = lambda *words: print("second." + " ".join("x" + w.hex() if isinstance(w, bytes) else str(w) for w in words))
some = lambda lo=0, hi=80: rng.randbytes(rng.randrange(lo, hi))
HASH = {1: SHA256(), 2: SHA384(), 3: SHA512()}
NIST = {16: (ec.SECP256R1(), "p256", 32), 17: (ec.SECP384R1(), "p384", 48), 18: (ec.SECP521R1(), "p521", 66)}
MONT = {32: (x25519.X25519PrivateKey, "curve25519", 32), 33: (x448.X448PrivateKey, "curve448", 56)}
OWN = {16: 1, 17: 2, 18: 3, 32: 1, 33: 3}

def pair(kem):
    """A private and a public key as strings, and the private key for each package."""
    if kem in NIST:
        curve, name, size = NIST[kem]
        d = rng.randrange(1, curve.group_order)
        key = ec.derive_private_key(d, curve)
        public = key.public_key().public_bytes(serialization.Encoding.X962, serialization.PublicFormat.UncompressedPoint)
        return d.to_bytes(size), public, key, ECC.construct(curve=name, d=d)
    kind, name, size = MONT[kem]
    seed = rng.randbytes(size)
    key = kind.from_private_bytes(seed)
    return seed, key.public_key().public_bytes_raw(), key, ECC.construct(curve=name, seed=seed)

for i in range(int(sys.argv[2])):
    kem, kdf, aead, mode = list(OWN)[i % 5], rng.choice(list(HASH)), rng.randrange(1, 4), i // 5 % 4
    (skR, pkR, R, r), (skS, pkS, S, s) = pair(kem), pair(kem)
    info, psk, psk_id = some(), some(32), some(1)
    dh = R.exchange(ec.ECDH(), S.public_key()) if kem in NIST else R.exchange(S.public_key())
    out("DH", kem, skR, pkS, "=>", dh)
    sender = HPKE.new(receiver_key=r.public_key(), aead_id=HPKE.AEAD(aead), info=info,
                      sender_key=s if mode & 2 else None, psk=(psk_id, psk) if mode & 1 else None)
    recipient = [kem, OWN[kem], aead, mode, sender.enc, skR, info, psk, psk_id, pkS if mode & 2 else b""]
    messages = [(some(), some(0, 200)) for _ in range(3)]
    sealed = [(aad, sender.seal(pt, aad)) for aad, pt in messages]
    out("receive", *recipient, *sum(sealed, ()), "=>", *(pt for _, pt in messages))
    out("receive", *recipient, *sealed[1], *sealed[0], "=> fail 4")
    context, L = some(), rng.randrange(1, 300)
    out("ReceiveExport", *recipient, context, L, "=>", sender.export(context, L))
    if kem != 33:
        suite = hpke.Suite({16: hpke.KEM.P256, 17: hpke.KEM.P384, 18: hpke.KEM.P521, 32: hpke.KEM.X25519}[kem],
                           [hpke.KDF.HKDF_SHA256, hpke.KDF.HKDF_SHA384, hpke.KDF.HKDF_SHA512][kdf - 1],
                           [hpke.AEAD.AES_128_GCM, hpke.AEAD.AES_256_GCM, hpke.AEAD.CHACHA20_POLY1305][aead - 1])
        pt = some()
        both = suite.encrypt(pt, R.public_key(), info=info)
        out("Open", kem, kdf, aead, 0, both[:len(pkR)], skR, info, b"", b"", b"", b"", both[len(pkR):], "=>", pt)

    ids = [rng.randrange(2 ** 16) for _ in range(rng.choice([1, 3]))]
    suite_id = (b"KEM" if len(ids) == 1 else b"HPKE") + b"".join(n.to_bytes(2) for n in ids)
    out("suite_id", *ids, "=>", suite_id)
    H, salt, label, data = HASH[kdf], some(0, 200), some(0, 14), some(0, 300)
    extract = lambda H, salt, suite_id, label, ikm: hmac.digest(salt, b"HPKE-v1" + suite_id + label + ikm, H.name)
    expand = lambda H, prk, suite_id, label, info, L: HKDFExpand(
        H, L, L.to_bytes(2) + b"HPKE-v1" + suite_id + label + info).derive(prk)
    prk = extract(H, salt, suite_id, label, data)
    out("LabeledExtract", kdf, salt, label, data, *ids, "=>", prk)
    out("LabeledExpand", kdf, prk, label, data, L, *ids, "=>", expand(H, prk, suite_id, label, data, L))
    own, kem_id = HASH[OWN[kem]], b"KEM" + kem.to_bytes(2)
    out("ExtractAndExpand", kem, salt, data, "=>",
        expand(own, extract(own, b"", kem_id, b"eae_prk", salt), kem_id, b"shared_secret", data, own.digest_size))
    suite_id = b"HPKE" + b"".join(n.to_bytes(2) for n in (kem, kdf, aead))
    out("response", kem, kdf, aead, prk, "=>", expand(H, prk, suite_id, b"sec", b"response key", 16 if aead == 1 else 32),
        expand(H, prk, suite_id, b"sec", b"response nonce", 12))
    if kem in NIST:
        curve, _, size = NIST[kem]
        ikm, k = rng.randbytes(size), rng.randrange(-2 ** 600, 2 ** 600)
        first = expand(own, extract(own, b"", kem_id, b"dkp_prk", ikm), kem_id, b"candidate", b"\0", size)
        out("GenerateKeyPair", kem, ikm, "=>", bytes([first[0] & (1 if kem == 18 else 255)]) + first[1:])
        out("integer", kem, k, "=>", (k % curve.group_order).to_bytes(size))
        out("public", kem, pkR[:-1] + bytes([pkR[-1] ^ 1]), "=> fail 1")
    w = rng.randrange(1, 20)
    a, b = rng.randbytes(w), rng.randbytes(w)
    out("I2OSP", int.from_bytes(a), w, "=>", a)
    out("OS2IP", a, "=>", int.from_bytes(a))
    out("ComputeNonce", a, int.from_bytes(b), "=>", bytes(p ^ q for p, q in zip(a, b)))
