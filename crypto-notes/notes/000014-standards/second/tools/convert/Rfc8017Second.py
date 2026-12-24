import json, re
from common import rsp

def tlv(tag, *parts):
    body = b"".join(parts)
    n = len(body).to_bytes((len(body).bit_length() + 7) // 8, "big")
    return bytes([tag]) + (bytes([len(body)]) if len(body) < 128 else bytes([128 + len(n)]) + n) + body

def items(X):
    """The encodings that follow one another in the contents of the encoding X."""
    def split(X):
        s = 2 if X[1] < 128 else 2 + X[1] - 128
        return s, s + (X[1] if X[1] < 128 else int.from_bytes(X[2:s], "big"))
    X, found = X[slice(*split(X))], []
    while X:
        s, end = split(X)
        found.append((X[:end], X[s:end]))
        X = X[end:]
    return found

integer = lambda i: tlv(2, i.to_bytes((i if i >= 0 else ~i).bit_length() // 8 + 1, "big", signed=True))
NIST = "06096086480165030402"
OIDS = {k: bytes.fromhex(v) for k, v in {
    "SHA-1": "06052b0e03021a", "SHA-224": NIST + "04", "SHA-256": NIST + "01", "SHA-384": NIST + "02",
    "SHA-512": NIST + "03", "SHA-512/224": NIST + "05", "SHA-512/256": NIST + "06"}.items()}
pkcs1 = lambda a: bytes.fromhex("06092a864886f70d0101") + bytes([a])
hash_id = lambda name, null=True: tlv(0x30, OIDS[name], b"\5\0" * null)
field = lambda tag, default, v: b"" if v == default else tlv(0xA0 + tag, v)
masks = lambda sha, mgf: (field(0, hash_id("SHA-1"), sha) +
                          field(1, tlv(0x30, pkcs1(8), hash_id("SHA-1")), tlv(0x30, pkcs1(8), mgf)))
oaep_params = lambda sha, mgf, L: tlv(0x30, masks(sha, mgf), field(
    2, tlv(0x30, pkcs1(9), tlv(4)), tlv(0x30, pkcs1(9), tlv(4, L))))
pss_params = lambda sha, mgf, sLen: tlv(0x30, masks(sha, mgf), field(2, integer(20), integer(sLen)))
x = lambda X: "x" + X.hex()
join = lambda xs: " ".join(map(str, xs))

def private_key(der, n, e, d, p, q, dP, dQ, qInv, others):
    """The lines for an RSAPrivateKey whose numbers the source gives apart. The primes are taken to be prime."""
    second, r = [p, q, dP, dQ, qInv, *sum(others, [])], [p, q] + [o[0] for o in others]
    yield f"second.RSAPrivateKey {x(der)} => {join([int(bool(others)), n, e, d] + second)}"
    yield f"second.RSAPrivateKey.keys {x(der)} => {join([n, e, n, d] + second)}"
    yield f"second.RSAPrivateKey.Consistent {x(der)} => 1"
    yield f"second.PublicKey.Fits {join([n, e] + r)} => 1"
    for K in [n, d], second:
        yield f"second.PrivateKey.Fits {join([n, e, len(r)] + r + K)} => 1"

def wycheproof(path):
    for g in json.load(open(path))["testGroups"]:
        kind, sha = g["type"], g.get("sha")
        key = {k: int(v, 16) if isinstance(v, str) else [[int(y, 16) for y in o] for o in v]
               for k, v in g.get("privateKey", g.get("publicKey")).items()}
        n, e, d = key["modulus"], key["publicExponent"], key.get("privateExponent")
        if asn := g.get("publicKeyAsn", g.get("keyAsn")):
            yield f"second.RSAPublicKey x{asn} => {n} {e}"
        if d:
            _, (algorithm, _), (_, der) = items(bytes.fromhex(g["privateKeyPkcs8"]))
            yield f"second.PKCS1Algorithm {x(algorithm)} => {x(pkcs1(1))}"
        if "prime1" in key:
            crt = [key[k] for k in ("prime1", "prime2", "exponent1", "exponent2", "coefficient")]
            yield from private_key(der, n, e, d, *crt, key.get("otherPrimeInfos", []))
        if kind == "RsassaPssWithParametersVerify":
            algorithm = items(bytes.fromhex(g["publicKeyDer"]))[0][0]
            yield (f"second.PKCS1Algorithm {x(algorithm)} => {x(OIDS[sha])} 1 {x(OIDS[g['mgfSha']])} 1 {g['sLen']} 1")
            continue
        for t in g["tests"]:
            M = "fail" if t["result"] == "invalid" else "x" + t["msg"]
            if kind == "RsaesOaepDecrypt":
                a = oaep_params(hash_id(sha), hash_id(g["mgfSha"]), bytes.fromhex(t["label"]))
                yield from (f"second.OAEP-DECRYPT {x(a)} {x(der)} {form} x{t['ct']} => {M}" for form in (1, 2))
            elif kind == "RsaesPkcs1Decrypt":
                yield from (f"second.PKCS1-DECRYPT x{t['ct']} {join(K)} => {M}" for K in ([n, d], crt))
            elif kind == "RsassaPkcs1Generate":
                yield f"second.PKCS1-SIGN-{sha} {x(OIDS[sha])} {M} {n} {d} => x{t['sig']}"
            elif kind == "RsassaPkcs1Verify":
                # What is only acceptable lacks the NULL parameters, which 9.2 asks for.
                yield f"second.PKCS1-VERIFY-{sha} {x(OIDS[sha])} {n} {e} x{t['msg']} x{t['sig']} => {int(t['result'] == 'valid')}"

def rsalabs(path):
    """The files of RSA Laboratories, where the hash function is SHA-1."""
    v, sha1 = {}, hash_id("SHA-1")
    for name, digits in re.findall(r"^# ([\w ]+): *\n((?:[0-9a-f ]+\n)*)", open(path).read(), re.M):
        v[name] = bytes.fromhex(digits.replace("\n", ""))
        number = lambda *names: [int.from_bytes(v[k], "big") for k in names]
        if name == "Coefficient":
            keys = number("Modulus", "Exponent"), number("Prime 1", "Prime 2", "Prime exponent 1", "Prime exponent 2", name)
        for K in map(join, keys) if name in ("Signature", "Encryption") else ():
            if "pss" in path:
                yield f"second.PSS-SIGN x3000 {x(v['Message to be signed'])} {x(v['Salt'])} {K} => {x(v[name])}"
            elif "sign" in path:
                yield f"second.PKCS1-SIGN-SHA-1 {x(OIDS['SHA-1'])} {x(v['Message to be signed'])} {K} => {x(v[name])}"
            elif "oaep" in path:
                yield f"second.OAEP-DECRYPT-SHA-1 {x(v[name])} {K} => {x(v['Message'])}"
            else:
                yield f"second.PKCS1-DECRYPT {x(v[name])} {K} => {x(v['Message'])}"

def cavp(path):
    last = None
    for r in rsp(path):
        if r.get("S") != last:
            last = r["S"]
            sha, K = r["SHAAlg"].replace("SHA", "SHA-"), f"{int(r['n'], 16)} {int(r['d'], 16)}"
            if "PSS" in path:
                a = pss_params(hash_id(sha), hash_id(sha), len(r["SaltVal"]) // 2)
                yield f"second.PSS-SIGN {x(a)} x{r['Msg']} x{r['SaltVal']} {K} => x{r['S']}"
            else:
                yield f"second.PKCS1-SIGN-{sha} {x(OIDS[sha])} x{r['Msg']} {K} => x{r['S']}"

FORMATS = {"second-wycheproof-rsa": wycheproof, "second-rsalabs": rsalabs, "second-cavp-rsa": cavp}
