import json, zlib
from Rfc7515 import b64, mgf1, signatures, uint, unb64, x, xor

def padding(key, alg, encrypted):
    """The CEK and the random values of RSA that give this JWE Encrypted Key."""
    EM = pow(int.from_bytes(encrypted), uint(key["d"]), uint(key["n"])).to_bytes(len(encrypted))
    if alg == "RSA1_5":
        return EM[2:EM.index(0, 2)]
    H, n = ("sha256", 32) if alg.endswith("256") else ("sha1", 20)
    return xor(EM[1:n + 1], mgf1(H, EM[n + 1:], n))

def decrypt(jwe, keys, want, serialization=0, only="", deflate=(b"", b""), substitute=b"", strict=False, understood=(), op="JWE"):
    """want is the plaintext and the flags, or None."""
    result = "fail" if want is None else f"{x(want[0])} b{want[1]}"
    return f"{op}.decrypt {x(strict, list(understood), *deflate, only, keys, substitute, serialization, jwe)} => {result}"

def encrypt(jwe, keys, plaintext, cek, serialization=0, deflate=(b"", b""), op="JWE"):
    """The operation that gives this JWE. A key comes with its random values, or None if they can be recovered."""
    if serialization == 0:
        o = dict(zip(["protected", "encrypted_key", "iv", "ciphertext", "tag"], jwe.split(".")))
    else:
        o = json.loads(jwe)
    protected, recipients = unb64(o["protected"]) if "protected" in o else None, []
    for r, (key, random) in zip(o.get("recipients", [o]), keys):
        alg = {**json.loads(protected or "{}"), **o.get("unprotected", {}), **r.get("header", {})}["alg"]
        if random is None:
            random = padding(key, alg, unb64(r["encrypted_key"])) if alg[:3] == "RSA" else b""
        recipients.append(x(r.get("header", {}), key, random))
    return f"{op}.encrypt {x(serialization, *deflate, protected, o.get('unprotected', {}), len(recipients))} " \
        f"{' '.join(recipients)} {x(unb64(o.get('aad', '')), plaintext, cek, unb64(o.get('iv', 'AA')))} => {x(jwe)}"

def appendices(path):
    v = json.load(open(path))
    octets = lambda s: [bytes.fromhex(h) for h in v[s]["octets"]]
    keys = {}
    for s in "A.1", "A.2", "A.3":
        plaintext, cek, jwe = octets("A.1" if s == "A.1" else "A.3")[0], octets(s + ".2")[0], v[s + ".7"]["text"][0]
        header, keys[s] = v[s + ".1"]["text"][0], json.loads(v[s + ".3"]["text"][0])
        for part in ".3", ".4", ".6":
            for o, t in zip(octets(s + part), v[s + part]["text"][-len(octets(s + part)):]):
                yield f"BASE64URL {x(o)} => {x(t)}"
        yield f"AAD {x(header, None)} => {x(*octets(s + '.5'))}"
        yield encrypt(jwe, [(keys[s], None)], plaintext, cek)
        yield decrypt(jwe, [keys[s]], (plaintext, 1))
        yield f"Kind.ofSegments {x(jwe)} => {x('JWE')}"
    general, flattened = v["A.4.7"]["text"][0], v["A.5"]["text"][0]
    yield f"AAD {x(v['A.4.2']['text'][0], None)} => {x(*octets('A.4.5'))}"
    yield encrypt(general, [(keys["A.2"], None), (keys["A.3"], None)], plaintext, cek, 1)
    yield encrypt(flattened, [(keys["A.3"], None)], plaintext, cek, 2)
    for these, flags in (["A.2", "A.3"], "11"), (["A.2"], "10"), (["A.3"], "01"), (["A.1"], None):
        yield decrypt(general, [keys[s] for s in these], flags and (plaintext, flags), 1)
    yield decrypt(flattened, [keys["A.3"]], (plaintext, 1), 2)

def computation(path):
    """Appendix B."""
    v = json.load(open(path))
    (K, MAC_KEY, ENC_KEY), (P, E), (A, AL), (IV,), _, (M,), (T,) = ([bytes.fromhex(h) for h in v[f"B.{i}"]["octets"]] for i in range(1, 8))
    yield f"keys {x('A128CBC-HS256', K)} => {x(MAC_KEY, ENC_KEY)}\nAL {x(A)} => {x(AL)}"
    yield f"M {x('A128CBC-HS256', MAC_KEY, A, IV, E)} => {x(M)}\nencrypt {x('A128CBC-HS256', K, IV, A, P)} => {x(E, T)}"

def password(path):
    """RFC 7517, Appendix C."""
    v = json.load(open(path))
    octets = lambda s: [bytes.fromhex(h) for h in v[s]["octets"]]
    key = {"kty": "oct", "k": b64(octets("C.4")[0])}
    yield encrypt(v["C.9"]["text"][0], [(key, b"")], octets("C.1")[0], octets("C.3")[0])
    yield decrypt(v["C.9"]["text"][0], [key], (octets("C.1")[0], 1))

def wycheproof(path):
    for g in json.load(open(path))["testGroups"]:
        for t in g["tests"]:
            if "jws" in t:
                yield from signatures(g, t)
                continue
            key, pt = g["private"], bytes.fromhex(t.get("pt", "666f6f"))
            deflate = (pt, COMPRESSED) if "CompressedPlaintext" in t["flags"] else (b"", b"")
            valid = t["result"] == "valid"
            yield decrypt(t["jwe"], [key], (pt, 1) if valid else None, only="" if valid else key["alg"], deflate=deflate)

# The content of the case Figure170 after decryption, which zlib inflates to the plaintext.
COMPRESSED = bytes.fromhex("6d8fc10dc2300c4557f90354dd010eac8038a6a943a24631721c55bdb1031b32096e2a0e489c1cf9fffffc73e306ef0a545a55b40a65544d7ec19a34623359a370bb479bfbda95797f95f7f365568d8429a99280ca3ce264eaf607b9103d2cbaa192175270d86d528de233578b6bb4c81eedd6a4874e398c3837fd420beb0f37d32105e7c9046e5326b8cc8586def4ce762af4bfb0511c5616ab793593503f8120c9aad70117e199c70f")

def outside(path):
    for c in json.load(open(path)):
        pt = c["plaintext"].encode()
        deflate = (pt, bytes.fromhex(c["compressed"])) if "compressed" in c else (b"", b"")
        assert "compressed" not in c or zlib.decompress(deflate[1], -15) == pt
        op = "OKP" if c["keys"][0]["kty"] == "OKP" else "JWE"
        yield decrypt(c["jwe"], c["keys"], (pt, "1" * len(c["keys"])), c["serialization"], deflate=deflate, op=op)

FORMATS = {"rfc7516": appendices, "rfc7516-computation": computation, "rfc7517-password": password, "wycheproof-jwe": wycheproof, "jwe": outside}
