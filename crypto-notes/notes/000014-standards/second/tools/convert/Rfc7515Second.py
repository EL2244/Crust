"""Formats for the second texts of RFC 7515, 7516, 7518 and 8037. Python's json module is the parser."""
import base64, json, os, re, zlib

class Object(list):
    """The members of a JSON object, in order and with duplicates."""

def parse(text):
    def refuse(_): raise ValueError
    return json.loads(text, object_pairs_hook=Object, parse_constant=refuse)

def code(v):
    """A JSON value in the postfix form of Run/Rfc7515Second.lean."""
    head = lambda tag, n: tag + n.to_bytes(4)
    if isinstance(v, dict): v = Object(v.items())
    if isinstance(v, Object): return b"".join(code(k) + code(a) for k, a in v) + head(b"o", len(v))
    if isinstance(v, list): return b"".join(map(code, v)) + head(b"a", len(v))
    if isinstance(v, str): return head(b"s", len(v.encode())) + v.encode()
    if type(v) is int: return head(b"i", len(str(v))) + str(v).encode()
    return {True: b"t", False: b"f", None: b"z"}.get(v, b"q") if type(v) is not float else b"q"

def ordered(v):
    if isinstance(v, dict): return Object(sorted((k, ordered(a)) for k, a in v.items()))
    return [ordered(a) for a in v] if isinstance(v, list) else v

x = lambda s: "-1" if s is None else "x" + (s.encode() if isinstance(s, str) else s).hex()
j = lambda v: "-1" if v is None else x(code(v))
out = lambda v: j(ordered(v))
enc = lambda s: base64.urlsafe_b64encode(s.encode() if isinstance(s, str) else s).decode().rstrip("=")
dec = lambda s: base64.urlsafe_b64decode(s + "==")

def table(*texts):
    """The texts that are JSON, each with its value."""
    pairs = {}
    for t in texts:
        try: pairs[x(t)] = j(parse(t.decode() if isinstance(t, bytes) else t))
        except (ValueError, AttributeError, TypeError): pass
    return "".join(f" {t} {v}" for t, v in pairs.items())

def texts(s):
    """A representation, and the headers that may be encoded in it."""
    found = [s]
    for part in [s.split(".")[0]] + re.findall(r'"protected"\s*:\s*"([^"]*)"', s):
        try: found.append(dec(part))
        except ValueError: pass
    return table(*found)

def validate(s, keys, result, acceptable=None, strict=1, extensions=(), op="jws-validate-compact"):
    return f"{op} {x(s)} {j(keys)} {j(acceptable)} {strict} {j(list(extensions))}{texts(s)} => {result}"

def decrypt(s, keys, result, acceptable=None, strict=1, extensions=(), substitute=b"", zipped=(b"", b""),
            op="jwe-decrypt-compact"):
    return (f"{op} {x(s)} {j(keys)} {j(acceptable)} {strict} {j(list(extensions))} {x(substitute)} "
            f"{x(zipped[0])} {x(zipped[1])}{texts(s)} => {result}")

def cases(path):
    for g in json.load(open(path))["testGroups"]:
        for t in g["tests"]:
            yield g, t

def usable(key, use, operation):
    """The keys that the application leaves after the filter of RFC 7515, Appendix D, and their algorithms."""
    keys = [k for k in key.get("keys", [key]) if k.get("use", use) == use and operation in k.get("key_ops", [operation])]
    return keys, [k["alg"] for k in keys if "alg" in k] or None

POLICY = ("jws_rsa_roca_key", "jws_mixedSymmetryKeyset", "jws_duplicate_kid")  # beyond these documents
DECODER = ("InvalidCharacterInsertedInHeader", "InvalidCharacterInsertedInPayload")  # on a library's decoder

def web(path):
    for g, t in cases(path):
        valid = t["result"] == "valid"
        t |= {k: json.dumps(t[k]) for k in ("jws", "jwe") if isinstance(t.get(k), dict)}
        if "jws" in t and g["comment"] not in POLICY and t["comment"] not in DECODER:
            s, (keys, algs) = t["jws"], usable(g.get("public", g["private"]), "sig", "verify")
            valid |= g["comment"] == "base64" and t["tcId"] in (367, 370)  # These equal the valid case 357.
            algs = None if g["comment"].startswith("rfc7520") else algs
            yield validate(s, keys, x(dec(s.split(".")[1])) if valid else "fail", algs)
            if "JsonSerialization" in t["flags"]:  # valid if it is JSON
                yield validate(s, keys, x("foo") + " 0" if table(s) else "fail", algs, op="jws-validate-json")
        elif "jwe" in t and ("pt" in t or not valid):
            s, (keys, algs) = t["jwe"], usable(g["private"], "enc", "decrypt")
            algs, zipped = ["dir" if a == "A128GCM" else a for a in algs], (b"", b"")
            if "CompressedPlaintext" in t["flags"]:
                from cryptography.hazmat.primitives.ciphers.aead import AESGCM
                from cryptography.hazmat.primitives.keywrap import aes_key_unwrap
                _, ek, iv, c, tag = map(dec, s.split("."))
                M = AESGCM(aes_key_unwrap(dec(keys[0]["k"]), ek)).decrypt(iv, c + tag, s.split(".")[0].encode())
                zipped = zlib.decompress(M, -15), M
            if "JsonSerialization" in t["flags"]:
                yield decrypt(s, keys, x("foo") + " 0", algs, op="jwe-decrypt-json")
            for n in [0] + [16, 32] * ("ModifiedPkcs15Padding" in t["flags"]):
                yield decrypt(s, keys, "x" + t["pt"] if valid else "fail", algs, substitute=bytes(n), zipped=zipped)

def cbc(path):
    name = os.path.basename(path)[:13].upper().replace("_", "-")
    for _, t in cases(path):
        head = f"content {x(name)} x{t['key']} x{t['iv']} x{t['aad']}"
        if t["result"] == "valid":
            yield f"{head} x{t['msg']} => x{t['ct']} x{t['tag']}"
        yield f"{head} x{t['ct']} x{t['tag']} => {'x' + t['msg'] if t['result'] == 'valid' else 'fail'}"

def ecdh(path):
    for _, t in cases(path):
        yield f"ecdh 1 {j(t['private'])} {j({'epk': t['public']})} 1 => {'x' + t['shared'] if t['result'] == 'valid' else 'fail'}"

def ecdsa(path):
    for g, t in cases(path):
        n = (g["publicKey"]["keySize"] + 7) // 8
        key = {"kty": "EC", "crv": f"P-{g['publicKey']['keySize']}"}
        key |= {c: enc(int(g["publicKey"]["w" + c], 16).to_bytes(n)) for c in "xy"}
        assert all(g.get("publicKeyJwk", key)[c] == key[c] for c in key)
        yield f"validate {x('ES' + g['sha'][4:])} {j(key)} x{t['msg']} x{t['sig']} => {1 if t['result'] == 'valid' else 'fail'}"

def eddsa(path):
    for g, t in cases(path):
        for e in 0, 1:
            yield f"eddsa-validate {e} {j(g['publicKeyJwk'])} x{t['msg']} x{t['sig']} => {1 if t['result'] == 'valid' else 'fail'}"

def xdh(path):
    for _, t in cases(path):
        for checks in 0, 1:
            refused = t["result"] == "invalid" or checks and not int(t["shared"], 16)
            yield f"xdh 1 {checks} {j(t['private'])} {j({'epk': t['public']})} x => {'fail' if refused else 'x' + t['shared']}"

FORMATS = {"second-jose-" + f.__name__: f for f in (web, cbc, ecdh, ecdsa, eddsa, xdh)}
