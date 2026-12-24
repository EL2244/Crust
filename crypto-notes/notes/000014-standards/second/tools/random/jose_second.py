"""JOSE operations from the primitives of the package cryptography, for the random vectors of the second texts.
Python's Mersenne Twister draws the inputs, and the random values of RSA are recovered from the outputs."""
import hashlib, hmac, json, os, random, sys, zlib
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "convert"))
from Rfc7515Second import Object, dec, decrypt, enc, j, out, table, validate, x
from cryptography.hazmat.primitives import hashes, padding as pkcs7
from cryptography.hazmat.primitives.asymmetric import ec, ed448, ed25519, padding, rsa, utils, x448, x25519
from cryptography.hazmat.primitives.ciphers import Cipher, algorithms, modes
from cryptography.hazmat.primitives.ciphers.aead import AESGCM
from cryptography.hazmat.primitives.kdf.concatkdf import ConcatKDFHash
from cryptography.hazmat.primitives.keywrap import aes_key_wrap
from Crypto.Util.number import getPrime

rng, count = random.Random(int(sys.argv[1])), int(sys.argv[2])
some = lambda: rng.randbytes(rng.choice([0, 1, 2, 3, 15, 16, 17, 31, 32, 33, rng.randrange(200)]))
flip = lambda s: (int.from_bytes(s) ^ 1 << rng.randrange(8 * len(s))).to_bytes(len(s))
uint = lambda n: enc(n.to_bytes(max(1, (n.bit_length() + 7) // 8)))
text = lambda v: json.dumps(v, indent=rng.choice([None, 1]), ensure_ascii=rng.choice([True, False]))
public = lambda k: {n: v for n, v in k.items() if n in ("kty", "crv", "x", "y", "n", "e", "k", "kid")}
SHA = {256: hashes.SHA256(), 384: hashes.SHA384(), 512: hashes.SHA512(), 160: hashes.SHA1()}
CURVES = {"P-256": ec.SECP256R1(), "P-384": ec.SECP384R1(), "P-521": ec.SECP521R1()}
OKP = {"Ed25519": (ed25519.Ed25519PrivateKey, 32), "Ed448": (ed448.Ed448PrivateKey, 57),
       "X25519": (x25519.X25519PrivateKey, 32), "X448": (x448.X448PrivateKey, 56)}
SIGNATURES = [f + n for f in ("HS", "RS", "ES", "PS") for n in ("256", "384", "512")] + ["none"]
ENC = {"A128CBC-HS256": 32, "A192CBC-HS384": 48, "A256CBC-HS512": 64, "A128GCM": 16, "A192GCM": 24, "A256GCM": 32}
ALG = ["RSA1_5", "RSA-OAEP", "RSA-OAEP-256", "dir", "ECDH-ES", "PBES2-HS256+A128KW", "PBES2-HS384+A192KW",
       "PBES2-HS512+A256KW"] + [f % n for f in ("A%dKW", "ECDH-ES+A%dKW", "A%dGCMKW") for n in (128, 192, 256)]

def rsa_key(bits=2048):
    while True:
        p, q = getPrime(bits // 2, rng.randbytes), getPrime(bits - bits // 2, rng.randbytes)
        if (p * q).bit_length() == bits and (p - 1) % 65537 and (q - 1) % 65537: break
    d = pow(65537, -1, (p - 1) * (q - 1))
    values = dict(n=p * q, e=65537, d=d, p=p, q=q, dp=d % (p - 1), dq=d % (q - 1), qi=pow(q, -1, p))
    key = rsa.RSAPrivateNumbers(p, q, d, values["dp"], values["dq"], values["qi"], rsa.RSAPublicNumbers(65537, p * q))
    return {"kty": "RSA"} | {n: uint(v) for n, v in values.items()}, key.private_key()
RSA = rsa_key(rng.choice([2048, 2049, 2055]))

def ec_key(crv, d=None):
    curve = CURVES[crv]
    key = ec.derive_private_key(d or rng.randrange(1, curve.group_order), curve)
    n, Q = (curve.key_size + 7) // 8, key.public_key().public_numbers()
    d = key.private_numbers().private_value
    return {"kty": "EC", "crv": crv, "x": enc(Q.x.to_bytes(n)), "y": enc(Q.y.to_bytes(n)), "d": enc(d.to_bytes(n))}, key

def okp_key(crv):
    d = rng.randbytes(OKP[crv][1])
    key = OKP[crv][0].from_private_bytes(d)
    return {"kty": "OKP", "crv": crv, "x": enc(key.public_key().public_bytes_raw()), "d": enc(d)}, key

oct_key = lambda k: {"kty": "oct", "k": enc(k)}
number = lambda jwk, name: int.from_bytes(dec(jwk[name]))

def unmask(name, seed, masked):
    mask = b"".join(hashlib.new(name, seed + i.to_bytes(4)).digest() for i in range(20))
    return bytes(a ^ b for a, b in zip(masked, mask))

def sign(alg, M, crv=None):
    """The key, the random octets, the random number and the signature."""
    if alg == "none": return oct_key(b""), b"", 1, b""
    if alg == "EdDSA":
        jwk, key = okp_key(crv or rng.choice(["Ed25519", "Ed448"]))
        return jwk, b"", 1, key.sign(M)
    H = SHA[int(alg[2:])]
    if alg[0] == "H":
        k = rng.randbytes(H.digest_size + rng.choice([0, 1, 100]))
        return oct_key(k), b"", 1, hmac.digest(k, M, H.name)
    if alg[0] == "R": return RSA[0], b"", 1, RSA[1].sign(M, padding.PKCS1v15(), H)
    if alg[0] == "P":
        S, n = RSA[1].sign(M, padding.PSS(padding.MGF1(H), H.digest_size), H), number(RSA[0], "n")
        EM = pow(int.from_bytes(S), 65537, n).to_bytes((n.bit_length() + 6) // 8)
        L = H.digest_size
        return RSA[0], unmask(H.name, EM[-L - 1:-1], EM[:-L - 1])[-L:], 1, S
    jwk, key = ec_key({"256": "P-256", "384": "P-384", "512": "P-521"}[alg[2:]])
    r, s = utils.decode_dss_signature(key.sign(M, ec.ECDSA(H, deterministic_signing=True)))
    n, size = key.curve.group_order, len(dec(jwk["x"]))
    k = pow(s, -1, n) * (int.from_bytes(hashlib.new(H.name, M).digest()) + r * number(jwk, "d")) % n
    return jwk, b"", k, r.to_bytes(size) + s.to_bytes(size)

def seal(name, K, A, P):
    """The initialization vector, the ciphertext and the tag."""
    if "GCM" in name:
        iv = rng.randbytes(12)
        C = AESGCM(K).encrypt(iv, P, A)
        return iv, C[:-16], C[-16:]
    iv, n, padder = rng.randbytes(16), len(K) // 2, pkcs7.PKCS7(128).padder()
    e = Cipher(algorithms.AES(K[n:]), modes.CBC(iv)).encryptor()
    E = e.update(padder.update(P) + padder.finalize()) + e.finalize()
    return iv, E, hmac.digest(K[:n], A + iv + E + (8 * len(A)).to_bytes(8), "sha" + name[-3:])[:n]

def manage(alg, name, cek, crv=None):
    """The recipient's key, the parameters, the random octets and number, the CEK and the Encrypted Key."""
    bits = int(alg[-5:-2]) if alg[-3].isdigit() and alg.endswith("KW") else 0
    if alg.startswith("RSA"):
        H = SHA[256 if alg.endswith("256") else 160]
        EK = RSA[1].public_key().encrypt(cek, padding.PKCS1v15() if alg == "RSA1_5" else padding.OAEP(padding.MGF1(H), H, None))
        EM = pow(int.from_bytes(EK), number(RSA[0], "d"), number(RSA[0], "n")).to_bytes(len(EK))
        L = H.digest_size
        return RSA[0], {}, EM[2:-len(cek) - 1] if alg == "RSA1_5" else unmask(H.name, EM[1 + L:], EM[1:1 + L]), 1, cek, EK
    if alg == "dir": return oct_key(cek), {}, b"", 1, cek, b""
    if alg.endswith("GCMKW"):
        K = rng.randbytes(int(alg[1:4]) // 8)
        iv, EK, tag = seal("GCM", K, b"", cek)
        return oct_key(K), {"iv": enc(iv), "tag": enc(tag)}, iv, 1, cek, EK
    if alg.startswith("PBES2"):
        P, S, c = some(), rng.randbytes(rng.choice([8, 9, 16])), rng.randrange(1, 20)
        K = hashlib.pbkdf2_hmac("sha" + alg[8:11], P, alg.encode() + b"\0" + S, c, bits // 8)
        return oct_key(P), {"p2s": enc(S), "p2c": c}, S, 1, cek, aes_key_wrap(K, cek)
    if alg[0] == "A":
        K = rng.randbytes(bits // 8)
        return oct_key(K), {}, b"", 1, cek, aes_key_wrap(K, cek)
    crv = crv or rng.choice(list(CURVES))
    (jwk, key), (epk, ephemeral) = ((ec_key if crv in CURVES else okp_key)(crv) for _ in "12")
    Z = ephemeral.exchange(*[ec.ECDH()] * (crv in CURVES), key.public_key())
    parties = {n: b"%d" % i + some() for i, n in enumerate(("apu", "apv")) if rng.randrange(2)}
    n, counted = bits // 8 or len(cek), lambda s: len(s).to_bytes(4) + s
    info = counted((alg if bits else name).encode()) + counted(parties.get("apu", b"")) + counted(parties.get("apv", b""))
    K = ConcatKDFHash(SHA[256], n, info + (8 * n).to_bytes(4)).derive(Z)
    parameters = {"epk": public(epk)} | {n: enc(v) for n, v in parties.items()}
    coins = (b"", number(epk, "d")) if crv in CURVES else (dec(epk["d"]), 1)
    return jwk, parameters, *coins, *((cek, aes_key_wrap(K, cek)) if bits else (K, b""))

def jws(alg, crv=None):
    P, payload = text({"alg": alg, "typ": rng.choice(["JOSE", "é\U0001d11e"])}), some()
    head = f"{enc(P)}.{enc(payload)}"
    key, X, k, S = sign(alg, head.encode(), crv)
    s, accept = f"{head}.{enc(S)}", [alg] if alg == "none" else None
    print(f"jws-create-compact {x(payload)} {x(P)} {j({})} {j([key])} {x(X)} {k}{table(P)} => {x(s)}")
    print(validate(s, [public(key)], x(payload), accept))
    print(validate(f"{head}.{enc(flip(S) if S else b'0')}", [public(key)], "fail 6", accept, op="jws-validate-compact-why"))

def jwe(alg, crv=None):
    name, plaintext = rng.choice(list(ENC)), some()
    key, parameters, X, k, cek, EK = manage(alg, name, rng.randbytes(ENC[name]), crv)
    header, M = {"alg": alg, "enc": name} | parameters, plaintext
    if rng.randrange(3) == 0:
        header["zip"], M = "DEF", zlib.compress(plaintext, wbits=-15)
    P = text(header)
    iv, C, T = seal(name, cek, enc(P).encode(), M)
    s = ".".join(map(enc, (P, EK, iv, C, T)))
    print(f"jwe-encrypt-compact {x(P)} {x(plaintext)} {x(M)} {x(cek)} {x(iv)} {j({})} {j([public(key)])} {x(X)} {k}{table(P)} => {x(s)}")
    print(decrypt(s, [key], x(plaintext), zipped=(plaintext, M)))
    print(decrypt(".".join(map(enc, (P, EK, iv, C, flip(T)))), [key], "fail 6", zipped=(plaintext, M), op="jwe-decrypt-compact-why"))
