import hashlib, json
from Rfc7515 import b64, unb64, x

bits = lambda s: "b" + "".join(f"{c:08b}" for c in s)
PUBLIC = {"EC": "kty crv x y", "RSA": "kty n e", "oct": "kty k", "OKP": "kty crv x"}
PRIVATE = {"EC": "d", "RSA": "d p q dp dq qi oth", "oct": "", "OKP": "d"}
public = lambda k: {n: k[n] for n in PUBLIC[k["kty"]].split()}
private = lambda k: {**public(k), **{n: k[n] for n in PRIVATE[k["kty"]].split() if n in k}}

def concat_kdf(Z, header, name, n):
    counted = lambda s: len(s).to_bytes(4) + s
    info = counted(name.encode()) + b"".join(counted(unb64(header.get(p, ""))) for p in ("apu", "apv")) + (8 * n).to_bytes(4)
    return b"".join(hashlib.sha256(i.to_bytes(4) + Z + info).digest() for i in (1, 2))[:n]

def appendices(path):
    v = json.load(open(path))
    for name, oid in v["A"].items():
        yield f"identifier {x(name)} => {oid.replace('.', ' ')}"
    for s, enc in ("B.1", "A128CBC-HS256"), ("B.2", "A192CBC-HS384"), ("B.3", "A256CBC-HS512"):
        y = lambda *names: x(*(bytes.fromhex(v[s][n]) for n in names))
        yield f"keys {x(enc)} {y('K')} => {y('MAC_KEY', 'ENC_KEY')}"
        yield f"AL {y('A')} => {y('AL')}"
        yield f"M {x(enc)} {y('MAC_KEY', 'A', 'IV', 'E')} => {y('M')}"
        yield f"encrypt {x(enc)} {y('K', 'IV', 'A', 'P')} => {y('E', 'T')}"
        yield f"decrypt {x(enc)} {y('K', 'IV', 'A', 'E', 'T')} => {y('P')}"
    (alice, bob, header, key), octets = v["C"]["text"], [bytes.fromhex(h) for h in v["C"]["octets"]]
    yield f"Z {x(bob, json.loads(header)['epk'])} => {x(octets[0])}"
    yield f"OtherInfo {x(header, 'A128GCM', 128)} => {bits(octets[8])}"
    yield f"ConcatKDF 128 {bits(octets[8])} {x(octets[0])} => {bits(octets[11])}"
    yield f"encryptKey {x(bob, unb64(json.loads(alice)['d']), header, b'', 16)} => {x(unb64(key), b'')}"
    yield f"decryptKey {x(bob, header, b'', 16)} => {x(octets[11])}"
    for n, s in (0, "AA"), (65537, "AQAB"):  # sections 2 and 6.3.1.2
        yield f"Base64urlUInt {n} => {x(s)}\nBase64urlUInt.decode {x(s)} => {n}"

def keys(path):
    """RFC 7517, Appendices A, B and C."""
    v = json.load(open(path))
    for s in "A.1", "A.2", "A.3", "B", "C.1":
        o = json.loads(v[s]["text"][0])
        for k in o.get("keys", [o]):
            yield f"Public {x(k)} => {x(public(k))}"
            yield f"Private {x(k)} => {x(private(k), public(k)) if 'd' in k or 'k' in k else 'fail'}"
    header, (password, salt, _) = v["C.2"]["text"][0], map(bytes.fromhex, v["C.4"]["octets"])
    yield f"PBES2.password {x(v['C.4']['text'][0])} => {x(password)}"
    yield f"PBES2.salt {x(header, json.loads(header)['alg'])} => {x(salt)}\nPBES2.count {x(header)} => 4096"
    key, cek, wrapped = {"kty": "oct", "k": b64(password)}, *(bytes.fromhex(v[s]["octets"][0]) for s in ("C.3", "C.5"))
    yield f"encryptKey {x(key, b'', header, cek, 32)} => {x(cek, wrapped)}"

def cases(path):
    return ((g, t) for g in json.load(open(path))["testGroups"] for t in g["tests"])

def composite(path):
    enc = path.split("/")[-1][:13].upper().replace("_", "-")
    for _, t in cases(path):
        y = lambda *names: " ".join("x" + t[n] for n in names)
        if t["result"] == "valid":
            yield f"encrypt {x(enc)} {y('key', 'iv', 'aad', 'msg')} => {y('ct', 'tag')}"
        yield f"decrypt {x(enc)} {y('key', 'iv', 'aad', 'ct', 'tag')} => {y('msg') if t['result'] == 'valid' else 'fail'}"

def agreement(op):
    return lambda path: (f"{op} {x(t['private'], t['public'])} => {'fail' if t['result'] == 'invalid' else 'x' + t['shared']}"
                         for _, t in cases(path))

def ecdsa(path):
    for g, t in cases(path):
        if "publicKeyJwk" in g:
            yield f"validate {x(g['publicKeyJwk'], 0, 'ES' + g['sha'][4:])} x{t['msg']} x{t['sig']} => {int(t['result'] == 'valid')}"

FORMATS = {"rfc7518": appendices, "rfc7517-keys": keys, "wycheproof-cbc-hmac": composite,
           "wycheproof-ecdh-jwk": agreement("Z"), "wycheproof-ecdsa-jwk": ecdsa}
