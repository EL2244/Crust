import json, re

def records(path):
    """Records with names in lower case. A value in quotation marks is text."""
    for part in open(path).read().split("COUNT")[1:]:
        fields = re.findall(r'^(\w+) ?= ?(".*"|\w*)$', part, re.M)
        yield {k.lower(): v[1:-1].encode().hex() if v[:1] == '"' else v for k, v in fields}

def aead(k, n, p, a, c, t, valid):
    if valid or len(n) != 24:
        yield f"aead-encrypt 29 x{k} x{n} x{p} x{a} => {'x' + c + t if valid else 'fail'}"
        yield f"chacha20-aead-encrypt x{a} x{k} x{n[8:]} x{n[:8]} x{p} => {f'x{c} x{t}' if valid else 'fail'}"
    yield f"aead-decrypt 29 x{k} x{n} x{a} x{c}{t} => {'x' + p if valid else 'fail'}"

def wycheproof(path):
    for g in json.load(open(path))["testGroups"]:
        for t in g["tests"]:
            yield from aead(t["key"], t["iv"], t["msg"], t["aad"], t["ct"], t["tag"], t["result"] == "valid")

def counter(path):
    for g in json.load(open(path))["testGroups"]:
        for t in g["tests"] * (g["algorithm"] == "ChaCha20-IETF"):
            c = int.from_bytes(bytes.fromhex(t["initialCounter"]), "little")
            yield f"chacha20 x{t['key']} {c} x{t['iv']} x{t['msg']} => {'x' + t['ct'] if t['result'] == 'valid' else 'fail'}"

def boringssl(path):
    for r in records(path):
        yield from aead(r["key"], r["nonce"], r["in"], r["ad"], r["ct"], r["tag"], True)

def openssl(path):
    for r in records(path):
        yield from aead(r["key"], r["iv"], r["plaintext"], r["aad"], r["ciphertext"], r["tag"], "result" not in r)

def poly1305(path):
    for k, m, t in re.findall(r'Key = (\w+)\nInput = ?(".*"|\w*)\nMAC = (\w+)', open(path).read()):
        yield f"poly1305 x{k} x{m[1:-1].encode().hex() if m[:1] == '"' else m} => x{t}"

FORMATS = {"boringssl-poly1305": poly1305, "wycheproof-counter": counter,
           "wycheproof-chacha": wycheproof, "boringssl-chacha": boringssl, "openssl-chacha": openssl}
