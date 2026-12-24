"""Formats for the second texts of RFC 8018, RFC 7914 and SP 800-132."""
import base64, hashlib, json, os, re

NAMES = {"sha1": "SHA-1", "sha224": "SHA-224", "sha256": "SHA-256", "sha384": "SHA-384", "sha512": "SHA-512"}
MOST = 100000  # Larger iteration counts are left to the first text.

def tests(path):
    name = NAMES.get((re.search(r"hmac(sha\d+)", path) or [0, 0])[1])
    return name, [t for g in json.load(open(path))["testGroups"] for t in g["tests"]]

def pbkdf2(path):
    name, cases = tests(path)
    for t in cases:
        if t["iterationCount"] <= MOST:
            yield f"pbkdf2-{name} x{t['password']} x{t['salt']} {t['iterationCount']} {t['dkLen']} => x{t['dk']}"

def pbes2(path):
    name, cases = tests(path)
    for t in cases:
        head = f"pbes2-{name} {int(re.search(r'aes_(\d+)', path)[1]) // 8} x{t['iv']} x{t['password']} x{t['salt']} {t['iterationCount']}"
        yield f"{head} 0 x{t['msg']} => x{t['ct']}" if t["tcId"] % 2 else f"{head} 1 x{t['ct']} => x{t['msg']}"

def cbc(path):
    for t in tests(path)[1]:
        if t["result"] == "valid":
            yield f"aes-cbc-pad x{t['key']} x{t['iv']} 0 x{t['msg']} => x{t['ct']}"
        yield f"aes-cbc-pad x{t['key']} x{t['iv']} 1 x{t['ct']} => {'x' + t['msg'] if t['result'] == 'valid' else 'fail 2'}"

def rfc6070(path):
    for P, S, c, n, dk in re.findall(r"PASSWORD = (.*)\nSALT = (.*)\nITERATIONS = (.*)\nLENGTH = (.*)\nDERIVED_KEY = (.*)", open(path).read()):
        P, S = (s.replace("\\0", "\0").encode().hex() for s in (P, S))
        if int(c) <= MOST:
            yield f"pbkdf2-SHA-1 x{P} x{S} {c} {n} => x{dk}"

def acvp(path, most=None):
    for g in json.load(open(path))["testGroups"]:
        for t in g["tests"]:
            if most is None or t["iterationCount"] * t["keyLen"] <= most:
                yield f"pbkdf-{g['hmacAlg']} x{t['password'].encode().hex()} x{t['salt']} {t['iterationCount']} {t['keyLen']} => x{t['derivedKey']}"

def split(der):
    """The encodings in a string of encodings, each with its contents."""
    parts = []
    while der:
        k = der[1] & 127 if der[1] > 127 else 0
        n = int.from_bytes(der[2:2 + k]) if k else der[1]
        parts.append((der[:2 + k + n], der[2 + k:2 + k + n]))
        der = der[2 + k + n:]
    return parts

def book(label, ecb, C):
    """The entries of the codebook that the ciphertext C needs."""
    k = ecb.block_size
    return b"".join(label + ecb.decrypt(C[i:i + k]) + C[i:i + k] for i in range(0, len(C), k))

def pkcs8(path):
    """An encrypted private key, decrypted with the package pycryptodome."""
    from Crypto.Cipher import AES, ARC2, DES, DES3
    from Crypto.Protocol.KDF import scrypt
    from Crypto.Util.Padding import unpad
    name = os.path.basename(path)
    P = {"enc2": b"baz", "enc-rsa-pkcs8": b"baz", "ec_": b"123456", "rsa-pbe": b"hunter2", "ed25519": b"hunter42",
         "rsa-rc2": b"Red Hat Enterprise Linux 7.4", "rsa": b"PolarSSLTest"}
    P = next((p for s, p in P.items() if name.startswith(s)), b"password")
    (alg, inner), (_, C) = split(split(base64.b64decode("".join(open(path).read().splitlines()[1:-1])))[0][1])
    (_, oid), (_, params) = split(inner)
    if oid.hex() == "2a864886f70d010503":
        (_, S), (_, c) = split(params)
        pairs, T = [], P + S
        for _ in range(int.from_bytes(c)):
            pairs.append(f"x{T.hex()} x{(T := hashlib.md5(T).digest()).hex()}")
        M = unpad(DES.new(T[:8], DES.MODE_CBC, T[8:]).decrypt(C), 8)
        entries = book(b"\1\0\0" + T[:8], DES.new(T[:8], DES.MODE_ECB), C)
        yield f"id-pbes1-MD5-table 64 16 1000 6 x{alg.hex()} 16 x{entries.hex()} x{P.hex()} 1 x{C.hex()} {' '.join(pairs)} => x{M.hex()}"
        return
    (_, kdf), (_, enc) = split(params)
    (_, kdf), (_, fields) = split(kdf)
    (_, enc), (_, iv) = split(enc)
    if "unknown" in name or "0iter" in name:
        yield f"id-pbes2 x{alg.hex()} {16 if '0iter' in name else 24} x x{P.hex()} 1 x{C.hex()} => fail"
        return
    n = {"0102": 16, "0116": 24, "012a": 32, "0307": 24, "0302": 16}[enc.hex()[-4:]]
    fields = split(fields)
    if kdf.hex() == "2b06010401da47040b":
        N, r, p = (int.from_bytes(f[1]) for f in fields[1:4])
        K = scrypt(P, fields[0][1], n, N, r, p)
    else:
        prf = split(fields[-1][1])[0][1][-1] if fields[-1][0][0] == 0x30 else 7
        K = hashlib.pbkdf2_hmac(list(NAMES)[prf - 7], P, fields[0][1], int.from_bytes(fields[1][1]), n)
    entries, new = b"", lambda *a: AES.new(K, *a)
    if enc.hex()[-4:] == "0307":
        new = lambda *a: DES3.new(K, *a)
        entries = book(b"\3\0\0" + K, new(DES3.MODE_ECB), C)
    elif enc.hex()[-4:] == "0302":
        (_, version), (_, iv) = split(iv)
        bits = {58: 128}[int.from_bytes(version)]
        new = lambda *a: ARC2.new(K, *a, effective_keylen=bits)
        entries = book(b"\2" + bits.to_bytes(2) + K, new(ARC2.MODE_ECB), C)
    cipher = new(AES.MODE_CBC, iv)
    M = unpad(cipher.decrypt(C), cipher.block_size)
    assert len(split(M)) == 1
    for direction, a, b in ((1, C, M), (0, M, C)):
        yield f"id-pbes2 x{alg.hex()} {n} x{entries.hex()} x{P.hex()} {direction} x{a.hex()} => x{b.hex()}"

def lines(path):
    """Published vectors in the operations of the first text. An identifier without a key length is left out."""
    for line in open(path):
        op, *a = line.split()
        name, result = op[op.find("SHA-"):], " ".join(a[a.index("=>"):]).replace("fail", "fail 2") if "=>" in a else ""
        if op.startswith("PBKDF2-SHA"):
            yield " ".join([f"pbkdf2-{name}", *a])
        elif op.startswith("PBES2-AES"):
            yield f"pbes2-{name} {a[3]} {a[4]} {a[0]} {a[1]} {a[2]} {int('Decr' in op)} {a[5]} {result}"
        elif op.startswith("AES-CBC-Pad"):
            yield f"aes-cbc-pad {a[0]} {a[1]} {int('decr' in op)} {a[2]} {result}"
        elif op == "PBMAC1" and a[-1] != "fail":
            fields = bytes.fromhex(a[0][1:])
            for place in 0, 1, 0, 1:
                fields = split(fields)[place][1]
            yield " ".join(["id-pbmac1", a[0], str(int.from_bytes(split(fields)[2][1])), *a[1:]])

FORMATS = {"second-pbkdf-lines": lines, "second-pbkdf2": pbkdf2, "second-pbes2": pbes2, "second-cbc-pad": cbc,
           "second-rfc6070": rfc6070, "second-pkcs8": pkcs8, "second-pbkdf-acvp": acvp,
           "second-pbkdf-acvp-short": lambda path: acvp(path, 300000)}
