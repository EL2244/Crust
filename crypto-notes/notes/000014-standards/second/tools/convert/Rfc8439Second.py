import json, re

def aead(k, n, p, a, c, valid):
    return [f"seal x{k} x{n} x{p} x{a} => x{c}"] * valid + [f"unseal x{k} x{n} x{a} x{c} => {'x' + p if valid else 'fail'}"]

def wycheproof(path):
    for g in json.load(open(path))["testGroups"]:
        for t in g["tests"]:
            yield t["key"], t["iv"], t["msg"], t["aad"], t["ct"] + t["tag"], t["result"] == "valid"

def records(path, *names):
    """Records of lines NAME = VALUE, where a value in quotation marks is text."""
    for part in open(path).read().split("COUNT")[1:]:
        r = {k: v[1:-1].encode().hex() if v.startswith('"') else v for k, v in re.findall(r"^(\w+) ?= *(.*)$", part, re.M)}
        k, n, p, a, c, t = (r[name] for name in names)
        yield k, n, p, a, c + t, "Result" not in r

READERS = {"wycheproof": wycheproof, "boringssl": lambda path: records(path, "KEY", "NONCE", "IN", "AD", "CT", "TAG"),
           "openssl": lambda path: records(path, "Key", "IV", "Plaintext", "AAD", "Ciphertext", "Tag")}
FORMATS = {f"second-chacha-{name}": lambda path, read=read: [l for r in read(path) for l in aead(*r)]
           for name, read in READERS.items()}
