import base64, hashlib, json, os, re
from Fips180 import sha_name

PASSWORDS = {"ec_private_key_encrypted": b"123456", "ed25519-scrypt": b"hunter42", "enc2-rsa-pkcs8": b"baz",
             "rsa-pbewithmd5anddescbc": b"hunter2", "rsa-rc2-cbc": b"Red Hat Enterprise Linux 7.4",
             "enc-rsa-3des": b"password", "enc-unknown-algorithm": b"password", "enc-unknown-kdf": b"password",
             "enc-unknown-pbkdf2-prf": b"password", "enc-rsa-pkcs8-pbkdf2-0iter": b"baz"}
PRFS = dict(zip(range(7, 14), ("sha1", "sha224", "sha256", "sha384", "sha512", "sha512_224", "sha512_256")))

def parts(x):
    """The identifier octet and contents of a DER encoding, and the encodings in the contents of a sequence."""
    def head(x):
        n = x[1] - 127 if x[1] > 127 else 0
        start = 2 + max(n - 1, 0)
        return start, start + (int.from_bytes(x[2:start], "big") if n else x[1])
    start, end = head(x)
    body, items = x[start:end], []
    while x[0] == 0x30 and body:
        items, body = items + [body[:head(body)[1]]], body[head(body)[1]:]
    return items if x[0] == 0x30 else int.from_bytes(body, "big") if x[0] == 2 else body

def table(alg, P, C):
    """The values of MD2, MD5, DES, Triple DES and RC2 that the scheme needs on this ciphertext (lean/Run/Rfc8018.lean)."""
    from Crypto.Cipher import ARC2, DES, DES3
    from Crypto.Hash import MD2, MD5, SHA1
    name, params = parts(alg)
    n, params, pairs = name[-1], parts(params), []
    if n != 13:
        H, T = {1: MD2, 4: MD2, 3: MD5, 6: MD5}.get(n, SHA1), P + parts(params[0])
        for _ in range(parts(params[1])):
            pairs += [(H.__name__[-3:].encode() + T, H.new(T).digest())] * (H != SHA1)
            T = H.new(T).digest()
        K, name, bits = T[:8], "DES" if n in (1, 3, 10) else "RC2", 64
    else:
        kdf, (name, enc) = [parts(x) for x in parts(parts(params[0])[1])], parts(params[1])
        name = {"2b0e030207": "DES", "2a864886f70d0307": "DES-EDE3", "2a864886f70d0302": "RC2"}.get(parts(name).hex())
        prf = "sha1" if isinstance(kdf[-1], int) else PRFS.get(kdf[-1][0][-1])
        if not name or not prf:
            return ""
        K = hashlib.pbkdf2_hmac(prf, P, kdf[0], kdf[1], {"DES": 8, "DES-EDE3": 24}.get(name) or kdf[2])
        if name == "RC2":
            version = parts(parts(enc)[0])
            bits = {160: 40, 120: 64, 58: 128}.get(version, version if isinstance(version, int) else 32)
    cipher = ARC2.new(K, 1, effective_keylen=bits) if name == "RC2" else (DES if name == "DES" else DES3).new(K, 1)
    name = f"RC2-{bits}".encode() if name == "RC2" else name.encode()
    for Y in (C[i:i + 8] for i in range(0, len(C) - 7, 8)):
        pairs += [(name + K + cipher.decrypt(Y), Y), (name + b"-inverse" + K + Y, cipher.decrypt(Y))]
    return "".join(f" x{q.hex()} x{a.hex()}" for q, a in pairs)

def both(info, P, M):
    """Decryption of an EncryptedPrivateKeyInfo, and encryption if M is its content."""
    alg, C = parts(info)
    C, op = parts(C), "PBES2" if parts(alg)[0][-1] == 13 else "PBES1"
    t = table(alg, P, C)
    yield f"{op}-Decryption x{alg.hex()} x{P.hex()} x{C.hex()}{t} => {'fail' if M is None else 'x' + M.hex()}"
    if M is not None:
        yield f"{op}-Encryption x{alg.hex()} x{P.hex()} x{M.hex()}{t} => x{C.hex()}"

def pyca_pkcs8(path):
    from cryptography.hazmat.primitives import serialization
    pem, P = open(path, "rb").read(), PASSWORDS.get(os.path.basename(path)[:-4], b"PolarSSLTest")
    try:
        M = serialization.load_pem_private_key(pem, P).private_bytes(
            serialization.Encoding.DER, serialization.PrivateFormat.PKCS8, serialization.NoEncryption())
    except ValueError:
        M = None
    return both(base64.b64decode(re.search(rb"KEY-+(.*?)-", pem, re.S)[1]), P, M)

def pyca_pbkdf2(path, large):
    for record in open(path).read().split("COUNT")[1:]:
        r = dict(map(str.strip, l.split("=")) for l in record.splitlines()[1:] if "=" in l)
        P, S = (r[k].replace("\\0", "\0").encode().hex() for k in ("PASSWORD", "SALT"))
        if (int(r["ITERATIONS"]) > 10 ** 5) == large:
            yield f"PBKDF2-SHA-1 x{P} x{S} {r['ITERATIONS']} {r['LENGTH']} => x{r['DERIVED_KEY']}"

def wycheproof(path):
    return (t for g in json.load(open(path))["testGroups"] for t in g["tests"])

def wycheproof_pbkdf2(path, nist=False):
    """The case with 2^24 iterations is that of RFC 6070. SP 800-132 takes the cases within its limits."""
    for t in wycheproof(path):
        P, S, c, n = t["password"], t["salt"], t["iterationCount"], t["dkLen"]
        if c < 10 ** 5 and (not nist or n >= 14 and len(S) >= 32):
            yield f"PBKDF{'2' * (not nist)}-{sha_name(os.path.basename(path))} x{P} x{S} {c} {n * (8 if nist else 1)} => x{t['dk']}"

def wycheproof_pbes2(path):
    name = os.path.basename(path)
    for t in wycheproof(path):
        args = f"{sha_name(name[:-14])} x{t['password']} x{t['salt']} {t['iterationCount']} {int(name[-13:-10]) // 8} x{t['iv']}"
        yield f"PBES2-AES-Encryption-{args} x{t['msg']} => x{t['ct']}" if t["tcId"] % 2 else \
              f"PBES2-AES-Decryption-{args} x{t['ct']} => x{t['msg']}"

def wycheproof_cbc_pad(path):
    for t in wycheproof(path):
        valid = t["result"] == "valid"
        yield f"AES-CBC-Pad-decrypt x{t['key']} x{t['iv']} x{t['ct']} => {'x' + t['msg'] if valid else 'fail'}"
        if valid:
            yield f"AES-CBC-Pad-encrypt x{t['key']} x{t['iv']} x{t['msg']} => x{t['ct']}"

def acvp_pbkdf(path, nist):
    for g in json.load(open(path))["testGroups"]:
        for t in g["tests"]:
            yield (f"PBKDF{'2' * (not nist)}-{g['hmacAlg'].replace('SHA2', 'SHA')} x{t['password'].encode().hex()} "
                   f"x{t['salt']} {t['iterationCount']} {t['keyLen'] // (1 if nist else 8)} => x{t['derivedKey']}")

FORMATS = {"pyca-pkcs8": pyca_pkcs8, "pyca-pbkdf2": lambda p: pyca_pbkdf2(p, False),
           "pyca-pbkdf2-large": lambda p: pyca_pbkdf2(p, True),
           "wycheproof-pbkdf2": wycheproof_pbkdf2, "wycheproof-pbkdf": lambda p: wycheproof_pbkdf2(p, True),
           "wycheproof-pbes2": wycheproof_pbes2, "wycheproof-cbc-pad": wycheproof_cbc_pad,
           "acvp-pbkdf2": lambda p: acvp_pbkdf(p, False), "acvp-pbkdf": lambda p: acvp_pbkdf(p, True)}
