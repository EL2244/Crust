import json
from acvp import cases, low
from common import botan, evp

def acvp_xof(path, keep=lambda g, t: True):
    string = lambda x, n: f"x{low(x, n)} {n}"
    text = lambda s: string(s.encode().hex(), 8 * len(s))
    for algorithm, g, t in cases(path):
        if not keep(g, t):
            continue
        name, strength = algorithm.split("-")
        op = name + "XOF" * g.get("xof", False) + strength
        S = string(x := t["customizationHex"], 4 * len(x)) if g["hexCustomization"] else text(t["customization"])
        if g["testType"] == "MCT":
            ranges = (g.get(k, 0) for k in ("minOutLen", "maxOutLen", "outLenIncrement", "minBlockSize", "maxBlockSize"))
            yield " ".join([f"{op}-monte x{t.get('msg') or t['tuple'][0]} {len(t['resultsArray'])}", *map(str, ranges),
                            "=>", *("x" + low(r["md"], r["outLen"]) for r in t["resultsArray"])])
        elif name == "KMAC":
            key = string(t["key"], t["keyLen"])
            if whole_bytes(t):
                op = f"KMAC{strength}-whole-bytes"
                key = f"{0 if g['xof'] else t['macLen']} {t['keyLen']} {string(t['key'], 4 * len(t['key']))}"
            args = f"{t['macLen']} {key} {string(t['msg'], t['msgLen'])} {S}"
            mac = low(t["mac"], t["macLen"])
            yield f"{op} {args} => x{mac}" if t.get("testPassed", True) else f"{op}-verify x{mac} {args} => b0"
        else:
            if name == "ParallelHash" and t["len"] % (8 * t["blockSize"]) < 8:
                t["len"] -= t["len"] % 8  # The files have no block for these last bits.
            args = {"cSHAKE": lambda: f"{string(t['msg'], t['len'])} {text(t['functionName'])} {S}",
                    "TupleHash": lambda: " ".join([S, *map(string, t["tuple"], t["len"])]),
                    "ParallelHash": lambda: f"{t['blockSize']} {string(t['msg'], t['len'])} {S}"}[name]()
            yield f"{op} {t['outLen']} {args} => x{low(t['md'], t['outLen'])}"

def whole_bytes(t):
    """The files take a key that ends within a byte as whole bytes, which changes nothing if its last bits are zero."""
    return t.get("keyLen", 0) % 8 and t["key"][-2:] != "00"

def short(g, t):
    """No Monte Carlo test, a key as in the text, and few blocks of ParallelHash, whose definition takes quadratic time."""
    return g["testType"] != "MCT" and not whole_bytes(t) and ("blockSize" not in t or t["len"] < 800 * t["blockSize"])

def wycheproof_kmac(path):
    data = json.load(open(path))
    for g in data["testGroups"]:
        for t in g["tests"]:
            yield (f"{data['algorithm']}-verify x{t['tag']} {g['tagSize']} x{t['key']} {g['keySize']} "
                   f"x{t['msg']} {4 * len(t['msg'])} x 0 => b{int(t['result'] == 'valid')}")

def whole(op, out, *strings):
    return f"{op} {4 * len(out)} {' '.join(f'x{x} {4 * len(x)}' for x in strings)} => x{out}"

def botan_xof(path):
    for name, r in botan(path):
        op = name.split("(")[0].replace("-", "")
        yield whole(op, r["Out"], *((r["Key"], r["In"], r.get("IV", "")) if "Key" in r else
                                    (r["In"], r.get("Name", ""), r.get("Salt", ""))))

def openssl_kmac(path):
    """The refusals are of lengths that the text admits."""
    for r in evp(path):
        if r.get("MAC", "").startswith("KMAC") and "Result" not in r:
            op = "KMAC" + "XOF" * ("1" in (r.get("XOF"), r.get("xof"))) + r["MAC"][4:]
            yield whole(op, r["Output"], r["Key"], r["Input"], r.get("Custom") or r.get("hexcustom", ""))

def rooterberg_kmac(path):
    data = json.load(open(path))
    for t in data["tests"]:
        yield whole(data["algorithm"]["primitive"].upper(), t["mac"], t["key"], t["msg"], data["algorithm"]["customization"])

FORMATS = {"rooterberg-kmac": rooterberg_kmac, "botan-xof": botan_xof, "openssl-kmac": openssl_kmac, "acvp-xof": acvp_xof, "wycheproof-kmac": wycheproof_kmac,
           "acvp-xof-short": lambda p: acvp_xof(p, short)}
