import base64, hashlib, json, zlib

ORDER = {"P-256": 0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551,
         "P-384": 2**384 - 0x389cb27e0bc8d220a7e5f24db74f58851313e695333ad68d,
         "P-521": 2**521 - 0x5ae79787c40d069948033feb708f65a2fc44a36477663b851449048e16ec79bf7}
b64 = lambda s: base64.urlsafe_b64encode(s).rstrip(b"=").decode()
unb64 = lambda s: base64.urlsafe_b64decode(s + "==")
uint = lambda s: int.from_bytes(unb64(s))
text = lambda v: json.dumps(v, separators=(",", ":"))

def x(*values):
    """Bytes, strings, JSON objects, integers, lists and None in the form of lean/Run/Rfc7515.lean."""
    one = lambda v: "fail" if v is None else str(int(v)) if isinstance(v, int) else \
        " ".join([str(len(v)), *map(one, v)]) if isinstance(v, list) else \
        "x" + (text(v).encode() if isinstance(v, dict) else v.encode() if isinstance(v, str) else v).hex()
    return " ".join(map(one, values))

def mgf1(H, seed, n):
    return b"".join(hashlib.new(H, seed + i.to_bytes(4)).digest() for i in range(n // 20 + 1))[:n]

xor = lambda a, b: bytes(i ^ j for i, j in zip(a, b))

def signer(key, alg, message, signature):
    """The key, and the random values that give this signature."""
    H, n = "sha" + alg[2:], int(alg[2:]) // 8 if alg[2:].isdigit() else 0
    if alg[:2] == "PS":
        EM = pow(int.from_bytes(signature), uint(key["e"]), uint(key["n"])).to_bytes(len(signature))
        EM = EM[-((uint(key["n"]).bit_length() + 6) // 8):]
        return key, xor(EM[:-n - 1], mgf1(H, EM[-n - 1:-1], len(EM)))[-n:], []
    if alg[:2] == "ES":
        r, s = (int.from_bytes(h) for h in (signature[:len(signature) // 2], signature[len(signature) // 2:]))
        e = int.from_bytes(hashlib.new(H, message).digest())
        return key, b"", [pow(s, -1, ORDER[key["crv"]]) * (e + r * uint(key["d"])) % ORDER[key["crv"]]]
    return key, b"", []

def validate(jws, keys, want, serialization=0, only="", unsecured=False, strict=False, understood=()):
    """want is the payload and the flags, or None."""
    result = "fail" if want is None else f"{x(want[0])} b{want[1]}"
    return f"JWS.validate {x(strict, list(understood), unsecured, only, keys, serialization, jws)} => {result}"

def create(jws, keys, serialization=0):
    """The operation that gives this JWS, with one private key for each signature."""
    if serialization == 0:
        protected, payload, signature = jws.split(".")
        o = {"payload": payload, "protected": protected, "signature": signature}
    else:
        o = json.loads(jws)
    operations = []
    for s, key in zip(o.get("signatures", [o]), keys):
        protected = unb64(s["protected"]) if "protected" in s else None
        alg = {**json.loads(protected or "{}"), **s.get("header", {})}["alg"]
        message = (s.get("protected", "") + "." + o["payload"]).encode()
        operations.append(x(protected, s.get("header", {}), *signer(key, alg, message, unb64(s["signature"]))))
    return f"JWS.create {x(serialization, unb64(o['payload']), len(operations))} {' '.join(operations)} => {x(jws)}"

def appendices(path):
    v = json.load(open(path))
    octets = lambda s: [bytes.fromhex(h) for h in v[s]["octets"]]
    payload, keys = octets("A.1.1")[1], {}
    for s in "A.1.1", "A.2.1", "A.3.1", "A.4.1":
        header, (signing, key, signature, jws) = octets(s)[0], v[s]["text"][-4:]
        keys[s] = key = json.loads(key)
        message = octets(s)[1] if s == "A.4.1" else payload
        yield f"BASE64URL {x(header)} => {x(v[s]['text'][1])}"
        yield f"ASCII {x(signing)} => {x(next(o for o in octets(s) if len(o) == len(signing)))}"
        yield f"JWS_Signing_Input {x(header, message)} => {x(signing)}"
        yield f"BASE64URL.decode {x(signature)} => {x(b''.join(octets(s)[-1 if s < 'A.3' else -2:]))}"
        yield create(jws, [key])
        yield validate(jws, [key], (message, 1))
    yield create(v["A.5"]["text"][-1], [None])
    yield validate(v["A.5"]["text"][-1], [], (payload, 1), unsecured=True)
    yield validate(v["A.5"]["text"][-1], [], None)
    for i in 0, 1:
        yield f"JOSE_Header {x(v['A.6.1']['text'][2 * i], v['A.6.2']['text'][i])} => {x(v['A.6.3']['text'][i])}"
    general, flattened = v["A.6.4"]["text"][0], v["A.7"]["text"][0]
    yield create(general, [keys["A.2.1"], keys["A.3.1"]], 1)
    yield create(flattened, [keys["A.3.1"]], 2)
    for these, flags in (["A.2.1", "A.3.1"], "11"), (["A.2.1"], "10"), (["A.3.1"], "01"), (["A.4.1"], None):
        yield validate(general, [keys[s] for s in these], flags and (payload, flags), 1)
    yield validate(flattened, [keys["A.3.1"]], (payload, 1), 2)
    chain = [base64.b64decode(c) for c in json.loads(v["B"]["text"][0])]
    yield f"x5c {x(chain)} => {x(v['B']['text'][0])}"
    yield f"x5c.chain {x(v['B']['text'][0])} => {x(*chain)}"
    yield f"BASE64URL {x(*octets('C'))} => {x(*v['C']['text'])}"
    yield f"BASE64URL.decode {x(*v['C']['text'])} => {x(*octets('C'))}"
    yield validate(v["E"]["text"][1], [], None, unsecured=True)
    yield validate(v["E"]["text"][1], [], (b"FAIL", 1), unsecured=True, understood=["http://example.com/UNDEFINED"])

# Cases that turn on "use", "key_ops" and key sets (RFC 7517), on a flawed key generator or on a library's decoder are left out.
OUTSIDE = {"rejectWrongUse", "rejectWrongKeyOps", "rejectsWrongUse", "rejectsKeyWithRocaVulnerability", "rejectsDuplicateKid",
           "rejectsValid", "invalid_use",
           "InvalidCharacterInsertedInHeader", "InvalidCharacterInsertedInPayload"}
# These equal the valid case 357.
CORRECTED = {367: "valid", 370: "valid"}

def signatures(g, t, corrected={}):
    keys = g.get("public", g["private"])
    keys = keys.get("keys", [keys])
    if {t["comment"], g["comment"]} & OUTSIDE:
        return
    valid = corrected.get(t["tcId"], t["result"]) == "valid"
    only = keys[0]["alg"] if not valid and len(keys) == 1 else ""
    yield validate(t["jws"], keys, (unb64(t["jws"].split(".")[1]), 1) if valid else None, only=only)
    if valid and "keys" not in g["private"]:
        yield create(t["jws"], [g["private"]])

def wycheproof(path):
    for g in json.load(open(path))["testGroups"]:
        for t in g["tests"]:
            yield from signatures(g, t, CORRECTED if "signature" in path else {})

FORMATS = {"rfc7515": appendices, "wycheproof-jws": wycheproof,
           "jws": lambda path: (line for key, jws in json.load(open(path))
                                for line in (create(jws, [key]), validate(jws, [key], (unb64(jws.split(".")[1]), 1))))}
