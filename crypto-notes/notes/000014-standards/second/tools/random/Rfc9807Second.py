#!/usr/bin/env python3
"""Rfc9807Second.py SEED COUNT: runs with the OPRF P256-SHA256 and changed messages, from hashlib and from HKDF, P-256,
X25519 and Argon2id in the package cryptography. Nothing is hashed to the curve: the elements
are multiples of the generator, and the client starts from randomized_password."""
import hashlib, hmac, random, sys
from cryptography.hazmat.primitives import hashes
from cryptography.hazmat.primitives.asymmetric import ec, x25519
from cryptography.hazmat.primitives.kdf.argon2 import Argon2id
from cryptography.hazmat.primitives.kdf.hkdf import HKDF, HKDFExpand
from cryptography.hazmat.primitives.serialization import Encoding, PublicFormat
rng = random.Random(int(sys.argv[1]))
x = lambda *s: " ".join("0" if t is None else "x" + t.hex() for t in s)
H, n = lambda m: hashlib.sha256(m).digest(), ec.SECP256R1.group_order
MAC = lambda k, m: hmac.digest(k, m, "sha256")
Extract = lambda ikm: MAC(b"", ikm)
Expand = lambda k, info, L: HKDFExpand(hashes.SHA256(), L, info).derive(k)
prefixed = lambda s: len(s).to_bytes(2) + s
label = lambda k, s, c, L=32: Expand(k, L.to_bytes(2) + bytes([7 + len(s)]) + b"OPAQUE-" + s + bytes([len(c)]) + c, L)
xor = lambda a, b: bytes(u ^ v for u, v in zip(a, b, strict=True))
base = lambda k: ec.derive_private_key(k % n, ec.SECP256R1()).public_key().public_bytes(Encoding.X962, PublicFormat.CompressedPoint)

def scalar(seed, info):
    """DeriveKeyPair of RFC 9497 with the counter 0."""
    dst = b"DeriveKeyPairOPRFV1-\0-P256-SHA256"; dst += bytes([len(dst)])
    b0 = H(bytes(64) + seed + prefixed(info) + b"\0" + b"\0\x30\0" + dst); b1 = H(b0 + b"\1" + dst)
    return int.from_bytes((b1 + H(xor(b0, b1) + b"\2" + dst))[:48]) % n

def clamp(s):
    return bytes([s[0] & 248]) + s[1:31] + bytes([s[31] & 127 | 64])

# A key is the encoded private key and the public key, and dh takes two keys.
def P256(seed):
    k = scalar(seed, b"OPAQUE-DeriveDiffieHellmanKeyPair"); return k.to_bytes(32), base(k)
def X25519(seed):
    return clamp(seed), x25519.X25519PrivateKey.from_private_bytes(seed).public_key().public_bytes_raw()
GROUPS = [("P256", P256, lambda a, b: base(int.from_bytes(a[0]) * int.from_bytes(b[0])), [b"\2" + bytes(31) + b"\1", bytes(33)]),
          ("curve25519", X25519, lambda a, b: x25519.X25519PrivateKey.from_private_bytes(a[0]).exchange(
              x25519.X25519PublicKey.from_public_bytes(b[1])), [bytes(32), b"\1" + bytes(31)])]
flip = lambda s, i: s[:i] + bytes([s[i] ^ 1 << rng.randrange(8)]) + s[i + 1:]

for count in range(int(sys.argv[2])):
    name, pair, dh, bad = GROUPS[count % 2]
    context, credential = rng.randbytes(rng.randrange(20)), rng.randbytes(rng.randrange(20))
    out = lambda op, *s: print(f"P256-{name}-{op} 0 {x(context)}", *s)
    idS, idU = (rng.choice([None, rng.randbytes(rng.randrange(1, 20))]) for _ in range(2))
    rwd, oprf_seed, nonce, masking_nonce, nonceU, nonceS, seedU, seedS, seed = (rng.randbytes(32) for _ in range(9))
    S, eU, eS, U = pair(seed), pair(seedU), pair(seedS), pair(Expand(rwd, nonce + b"PrivateKey", 32))
    out("derive", x(seed), "=>", x(*S)); out("DH", x(S[0], U[1]), "=>", x(dh(S, U))); out("validate", x(S[1]), "=>")
    for B in bad:
        out("DH", x(S[0], B), "=> fail 8"); out("validate", x(B), "=>", "fail 8" * (name == "P256"))
    s, u = idS or S[1], idU or U[1]
    credentials = S[1] + prefixed(s) + prefixed(u)
    omitted = nonce + S[1] + b"".join(prefixed(i) for i in (idS, idU) if i)
    out("message", x(nonce, S[1], U[1], idS, idU), "=>", x(nonce + credentials, nonce + credentials, omitted))
    out("message", x(nonce, S[1], U[1], b"", idU), "=> fail 7", x(nonce + S[1] + b"\0\0" + prefixed(u)),
        x(nonce + S[1] + b"\0\0" + (prefixed(idU) if idU else b"")))
    envelope = nonce + MAC(Expand(rwd, nonce + b"AuthKey", 32), nonce + credentials)
    masking_key, export_key = Expand(rwd, b"MaskingKey", 32), Expand(rwd, nonce + b"ExportKey", 32)
    record = U[1] + masking_key + envelope
    out("Store-again", x(rwd, S[1], idS, idU, nonce), "=>", x(record, export_key))
    out("Store-again", x(rwd, S[1], idS, idU), "fail => fail 10")
    out("Recover", x(rwd, S[1], idS, idU, envelope), "=>", x(U[1], credentials, export_key))
    out("Recover", x(rwd, S[1], idS, idU, flip(envelope, rng.randrange(64))), "=> fail 4")
    out("Recover", x(rwd, S[1], idS, u + b"\0", envelope), "=> fail 4")
    out("fake-generate", x(seed, masking_key), "=>", x(S[1] + masking_key + bytes(64)))
    out("fake-generate", "fail", x(masking_key), "=> fail 10"); out("fake-generate", x(seed), "fail => fail 10")
    k, r = scalar(Expand(oprf_seed, credential + b"OprfKey", 32), b"OPAQUE-DeriveKeyPair"), rng.randrange(1, n)
    out("oprf_key", x(oprf_seed, credential), "=>", x(k.to_bytes(32)))
    out("server-register", x(S[1], credential, oprf_seed, base(r), record), "=>", x(record))
    out("server-register", x(S[1], credential, oprf_seed, base(r), record[1:]), "=> fail 7")
    out("server-register", x(S[1], credential, oprf_seed, base(r) + b"\0", record), "=> fail 7")
    out("server-register", x(S[1], credential, oprf_seed, bytes(33), record), "=> fail 2")
    out("server-register", x(S[1], credential, oprf_seed, base(r), bad[0] + record[len(U[1]):]), "=>",
        "fail 8" if name == "P256" else x(bad[0] + record[32:]))
    # With the blind 1, the evaluated element is the one that Finalize hashes.
    password, N = rng.randbytes(rng.randrange(30)), rng.choice([0, 2, 4])
    y = H(prefixed(password) + prefixed(base(r)) + b"Finalize")
    stretched = hashlib.scrypt(y, salt=bytes(16), n=N, r=8, p=1, dklen=32) if N else y
    print(f"P256-{name}-randomized_password {N} x", x(password), 1, x(base(r)), "=>", x(Extract(y + stretched)))
    out("client-register", x(password, idS, idU), 1, x(nonce, bytes(33) + S[1]), "=> fail 2")
    out("client-register", x(password, idS, idU), 1, x(nonce, base(r) + S[1][1:]), "=> fail 7")
    out("client-register", x(password, idS, idU), 1, "fail", x(base(r) + S[1]), "=> fail 10")
    if name == "P256":
        out("client-register", x(password, idS, idU), 1, x(nonce, base(r) + bad[0]), "=> fail 8")
    ke1 = base(r) + nonceU + eU[1]
    pad = Expand(masking_key, masking_nonce + b"CredentialResponsePad", len(S[1]) + 64)
    said = base(r * k) + masking_nonce + xor(pad, S[1] + envelope) + nonceS + eS[1]
    transcript = prefixed(u) + ke1 + prefixed(s) + said
    preamble, ikm = b"OPAQUEv1-" + prefixed(context) + transcript, dh(eU, eS) + dh(eU, S) + dh(U, eS)
    handshake, session = (label(Extract(ikm), t, H(preamble)) for t in (b"HandshakeSecret", b"SessionKey"))
    Km2, Km3 = label(handshake, b"ServerMAC", b""), label(handshake, b"ClientMAC", b"")
    ke2 = said + MAC(Km2, H(preamble)); ke3 = MAC(Km3, H(preamble + ke2[-32:]))
    out("Preamble", x(u, s, ke1, said), "=>", x(preamble)); out("Preamble", x(b"", b"", ke1, said), "=>",
        x(b"OPAQUEv1-" + prefixed(context) + b"\0\0" + ke1 + b"\0\0" + said))
    out("keys", x(idS, idU, seedS, *S, U[1], ke1, ke2), "=>", x(handshake, Km2, Km3))
    server = lambda *draws: x(idS, idU, *S, record, credential, oprf_seed) + " " + " ".join(
        "fail" if i in draws else x(d) for i, d in enumerate((masking_nonce, nonceS, seedS)))
    out("server-login", server(), x(ke1, None), "=>", x(ke2)); out("server-login", server(), x(ke1, ke3), "=>", x(session))
    out("server-login", server(), x(ke1, flip(ke3, rng.randrange(32))), "=> fail 6")
    out("server-login", server(), x(ke1, ke3[1:]), "=> fail 7"); out("server-login", server(), x(ke1[1:], None), "=> fail 7")
    out("server-login", server(), x(bytes(33) + ke1[33:], None), "=> fail 2")
    out("server-login", server(), x(ke1[:65] + bad[0], None), "=> fail 8")
    out("server-login", server(count % 3), x(ke1, None), "=> fail 10")
    # The client's own blinded element is not that of this KE1, so only the envelope is accepted.
    backup = x(password, rwd), 1, x(nonceU, seedU, idS, idU)
    out("client-backup", *backup, x(ke2), "=> fail 5")
    out("client-backup", *backup, x(flip(ke2, rng.randrange(33, 129 + len(S[1])))), "=> fail 4")
    out("client-backup", *backup, x(said[:-len(S[1])] + bad[0] + ke2[-32:]), "=> fail 8")
    out("client-login", x(password, idS, idU), 1, x(nonceU, seedU, ke2), "=> fail 4")
    out("client-login", x(password, idS, idU), 1, x(nonceU, seedU, ke2[1:]), "=> fail 7")
    out("client-login", x(password, idS, idU), 1, *rng.choice([("fail", x(seedU)), (x(nonceU), "fail")]), x(ke2), "=> fail 10")
    t, c, L = bytes(rng.choices(range(32, 127), k=rng.choice([1, 9, 248]))), rng.randbytes(rng.choice([0, 9, 255])), rng.randrange(1, 99)
    out("Expand-Label", x(rwd, t, c), L, "=>", x(label(rwd, t, c, L)))
    for t, c, L, e in (b"", b"", 1, 7), (b"a" * 249, b"", 1, 7), (b"a", bytes(256), 1, 7), (b"a", b"", 8161, 9), (b"a", b"", 65536, 7):
        out("Expand-Label", x(rwd, t, c), L, "=> fail", e)
    out("Expand-Label", x(rwd[1:], b"a", b""), "1 => fail 9")
    for t in b"HMQV", b"SIGMA-I":
        out("alternate", x(t, u, s, ke1, said), "=>", x(t + transcript))
    out("SIGMA-I", x(eU[0], U[0], eS[1], S[1]), "=>", x(dh(eU, eS)))
    exponent = lambda epk, role, m: int.from_bytes(H(prefixed(epk) + prefixed(context) + prefixed(role))) % m
    m = rng.choice([256, 2 ** 256]); eu, es = exponent(eU[1], b"client", m), exponent(eS[1], b"server", m)
    out("exponent", m, x(eU[1], context, b"client"), "=>", eu)
    a, b, c, d = (rng.randrange(1, n) for _ in range(4))
    out("HMQV", a, b, eu, x(base(c), base(d)), es, "=>", x(base((a + eu * b) * (c + es * d))))
    # A derivation that fails, and the nonces that are drawn again.
    nonces = iter(lambda: rng.randbytes(32), None); tried = [next(nonces)]
    while Expand(rwd, tried[-1] + b"PrivateKey", 32)[0] % 2 == 0:
        tried.append(next(nonces))
    U, nonce = X25519(Expand(rwd, tried[-1] + b"PrivateKey", 32)), tried[-1]
    tag = MAC(Expand(rwd, nonce + b"AuthKey", 32), nonce + seed + prefixed(seed) + prefixed(U[1]))
    print("P256-rare-Store-again 0 x", x(rwd, seed, None, None, *tried), "=>",
          x(U[1] + masking_key + nonce + tag, Expand(rwd, nonce + b"ExportKey", 32)))
    print("P256-rare-Store-again 0 x", x(rwd, seed, None, None, *tried[:-1]), "fail => fail 10")
    if tried[1:]:
        print("P256-rare-Recover 0 x", x(rwd, seed, None, None, tried[0] + tag), "=> fail 3")
    T, m = rng.choice([32, 64]), rng.randrange(32, 70)
    print("Argon2id", T, m, x(y), "=>", x(Argon2id(salt=bytes(16), length=T, iterations=1, lanes=4, memory_cost=m).derive(y)))
