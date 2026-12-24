import json, re
from Rfc8032 import cctv

def lines(name, key, public, message, context, signature):
    yield f"{name}-sign x{key} x{message} x{context} => x{public} x{signature}"
    yield f"{name}-verify x{public} x{message} x{signature} x{context} => b11"

def rfc(path):
    """Section 7 of the RFC's text."""
    text = re.sub(r"Josefsson & Liusvaara\s+Informational\s+\[Page \d+\]\s+RFC 8032\s+EdDSA: Ed25519 and Ed448\s+January 2017",
                  " ", open(path).read())
    text = text[text.index("-----TEST 1"):text.index("8.1. Side-Channel", text.index("-----TEST 1"))]
    h = r"((?:\s+[0-9a-f]+\b)*)\s+"
    for m in re.finditer(rf"ALGORITHM:\s+(\w+)\s+SECRET KEY:{h}PUBLIC KEY:{h}MESSAGE \(.*?\):{h}(?:CONTEXT:{h})?SIGNATURE:{h}", text):
        key, public, message, context, signature = ("".join((g or "").split()) for g in m.groups()[1:])
        yield from lines(m[1], key, public, message, context, signature)

def acvp(path):
    for g in json.load(open(path))["testGroups"]:
        name = g["curve"].replace("ED-", "Ed") + "ph" * g.get("preHash", False)
        for t in g["tests"]:
            if "testPassed" not in t:
                yield from lines(name, g["d"], g["q"], t["message"], t.get("context", ""), t["signature"])
            else:
                yield f"{name}-verify x{t['q']} x{t['message']} x{t['signature']} x => b{'11' if t['testPassed'] else '00'}"

def wycheproof(path):
    for g in json.load(open(path))["testGroups"]:
        name = {"edwards25519": "Ed25519", "edwards448": "Ed448"}[g["publicKey"]["curve"]]
        for t in g["tests"]:
            yield f"{name}-verify x{g['publicKey']['pk']} x{t['msg']} x{t['sig']} x => b{'11' if t['result'] == 'valid' else '00'}"

def flags(path):
    for A, M, sig, multiplied, plain, _ in cctv(path):
        op, bits = ("multiplied", [multiplied]) if plain is None else ("verify", [multiplied, plain])
        yield f"Ed25519-{op} x{A} x{M} x{sig} x => b" + "".join(str(+b) for b in bits)

FORMATS = {"second-cctv-ed25519": flags,
           "rfc8032-second-text": rfc, "rfc8032-second-acvp": acvp, "rfc8032-second-wycheproof": wycheproof}
