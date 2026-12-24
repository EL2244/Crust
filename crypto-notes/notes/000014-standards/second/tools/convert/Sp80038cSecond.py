import json, re

def ccm(k, t, n, p, a, c, valid):
    head = f"{t} {15 - len(n) // 2} {len(n) // 2}" if len(n) <= 30 else f"{t} 3 12"
    if valid:
        yield f"CCM-encrypt {head} x{k} x{n} x{p} x{a} => x{c}"
    yield f"CCM-decrypt {head} x{k} x{n} x{a} x{c} => {'x' + p if valid else 'fail'}"

def records(path):
    """The records of a CAVP file for CCM, where an empty string is written 00."""
    r = {}
    for part in open(path).read().split("\n\n"):
        r.update(re.findall(r"(\w+) = (\w+)", part))
        if "Count" in part:
            a, p = r["Adata"][:2 * int(r["Alen"])], r.get("Payload", "")[:2 * int(r["Plen"])]
            yield r["Key"], int(r["Tlen"]), r["Nonce"], p, a, r["CT"], r.get("Result") != "Fail"

def acvp(path):
    for g in json.load(open(path))["testGroups"]:
        for t in g["tests"]:
            yield t["key"], g["tagLen"] // 8, t["iv"], t["pt"], t["aad"], t["ct"], t["testPassed"]

def wycheproof(path):
    for g in json.load(open(path))["testGroups"]:
        for t in g["tests"]:
            yield t["key"], g["tagSize"] // 8, t["iv"], t["msg"], t["aad"], t["ct"] + t["tag"], t["result"] == "valid"

READERS = {"cavp": records, "acvp": acvp, "wycheproof": wycheproof}
FORMATS = {f"second-ccm-{name}": lambda path, read=read: [l for r in read(path) for l in ccm(*r)]
           for name, read in READERS.items()}
# xHEX*N stands for the string HEX written N times.
FORMATS["second-ccm-repeat"] = lambda path: [re.sub(r"x(\w+)\*(\d+)", lambda m: "x" + m[1] * int(m[2]), open(path).read())]
