"""NIST's ACVP files and Wycheproof's.
Left out: KMAC keys that are not whole bytes, and ParallelHash inputs whose last block is shorter than a byte."""
import json, Sp800185

def low(x, n):
    """The server puts the bits of a partial last byte at the top, and h2b at the bottom."""
    x = x[:(n + 7) // 8 * 2].lower()
    return "x" + (x[:-2] + f"{int(x[-2:], 16) >> -n % 8:02x}" if n % 8 else x)

def string(x, n):
    return f"{low(x, n)} {n}"

def acvp(path, kinds=("AFT", "MVT"), limit=None):
    data = json.load(open(path))
    name, k = data["algorithm"].split("-")
    for g in data["testGroups"]:
        op = name + "XOF" * g.get("xof", False) + k
        for t in g["tests"] * (g["testType"] in kinds):
            if "resultsArray" in t:
                blocks = f"{g['minBlockSize']} {g['maxBlockSize']} " if "blockSize" in t else ""
                for j, r in enumerate(t["resultsArray"]):
                    yield (f"second.{op}-monte {1000 * (j + 1)} {g['minOutLen']} {g['maxOutLen']} {g['outLenIncrement']} "
                           f"{blocks}x{t.get('msg') or t['tuple'][0]} => {low(r['md'], r['outLen'])}")
                continue
            if t.get("keyLen", 0) % 8 or "blockSize" in t and 0 < t["len"] % (8 * t["blockSize"]) < 8:
                continue
            s = t.get("customizationHex") or t["customization"].encode().hex()
            s, length = string(s, 4 * len(s)), t.get("outLen") or t["macLen"]
            out = low(t.get("md") or t["mac"], length)
            if name == "cSHAKE":
                n = t["functionName"].encode().hex()
                args = f"{length} {string(t['msg'], t['len'])} {string(n, 4 * len(n))} {s}"
            elif name == "KMAC":
                args = f"{length} {string(t['key'], t['keyLen'])} {string(t['msg'], t['msgLen'])} {s}"
            elif name == "TupleHash":
                args = f"{length} {s} " + " ".join(map(string, t["tuple"], t["len"]))
            else:
                args = f"{t['blockSize']} {length} {string(t['msg'], t['len'])} {s}"
            if limit and len(args) > limit:
                continue
            if "testPassed" in t:
                yield f"second.{op}-verify {out} {args} => b{int(t['testPassed'])}"
            else:
                yield f"second.{op} {args} => {out}"

def wycheproof(path):
    data = json.load(open(path))
    for g in data["testGroups"]:
        for t in g["tests"]:
            args = " ".join(string(t[f], 4 * len(t[f])) for f in ("key", "msg"))
            yield f"second.{data['algorithm']}-verify x{t['tag']} {g['tagSize']} {args} b => b{int(t['result'] == 'valid')}"

def renamed(name):
    return lambda path: ("second." + line for line in Sp800185.FORMATS[name](path))

FORMATS = {"second-botan-xof": renamed("botan-xof"), "second-openssl-kmac": renamed("openssl-kmac"),
           "second-rooterberg-kmac": renamed("rooterberg-kmac"),
           "second-acvp-sp800185": acvp, "second-acvp-sp800185-parts": lambda path: acvp(path, limit=2500),
           "second-acvp-sp800185-monte": lambda path: acvp(path, ("MCT",)), "second-wycheproof-kmac": wycheproof}
