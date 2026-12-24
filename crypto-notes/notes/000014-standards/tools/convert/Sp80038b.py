import json
from common import rsp
from Sp80038a import book, tdes

def cmac(cipher, t, m, tag, valid):
    if valid:
        yield f"CMAC {cipher} x{m} {t} => x{tag}"
    yield f"VER {cipher} {t} x{m} x{tag} => b{int(valid)}"

def rfc(key, t, m, tag, valid):
    """The cases with AES-128, for RFC 4493."""
    if len(key) == 33 and valid:
        yield f"AES-CMAC {key} x{m} {t} => x{tag}"
    if len(key) == 33 and t == 128:
        yield f"Verify_MAC {key} x{m} x{tag} => b{int(valid)}"
    if len(key) == 33:
        yield f"Verify_MAC {key} {t} x{m} x{tag} => b{int(valid)}"

def inputs(b, R, cipher, m):
    """The input blocks of the cipher, for a message of bytes."""
    double = lambda x: (x << 1) % 2**b ^ (R if x >> b - 1 else 0)
    size, found = b // 8, [0]
    key = double(cipher(0))
    if not m or len(m) % size:
        key, m = double(key), (m + b"\x80").ljust(len(m) // size * size + size, b"\0")
    chain = 0
    for i in range(0, len(m), size):
        found.append(chain ^ int.from_bytes(m[i:i + size]) ^ (key if i + size == len(m) else 0))
        chain = cipher(found[-1])
    return found

def examples(path, f):
    for r in rsp(path):
        m, tag = r["MESSAGE"], r["OUTPUT"]
        if "KEY" in r:
            yield from f("x" + r["KEY"], 128, m, tag, True)
        else:
            cipher = tdes(r["KEY1"], r["KEY2"], r["KEY3"])
            yield from f(book(64, cipher, inputs(64, 0x1b, cipher, bytes.fromhex(m))), 64, m, tag, True)

def acvp(path, f):
    for g in json.load(open(path))["testGroups"]:
        for t in g["tests"]:
            yield from f("x" + t["key"], g["macLen"], t["message"], t["mac"], t.get("testPassed", True))

def wycheproof(path, f):
    """A key of another length is no key of AES, so those cases are left out."""
    for g in json.load(open(path))["testGroups"]:
        for t in g["tests"] if g["keySize"] in (128, 192, 256) else []:
            yield from f("x" + t["key"], g["tagSize"], t["msg"], t["tag"], t["result"] == "valid")

FORMATS = {f"{name}-{kind}": lambda path, read=read, f=f: read(path, f)
           for name, read in (("nist", examples), ("acvp", acvp), ("wycheproof", wycheproof))
           for kind, f in (("cmac", cmac), ("rfc4493", rfc))}
