import json, re
from common import rsp

def ccm(k, t, n, p, a, c, valid):
    """Strings in hexadecimal, and t in octets. The length of the nonce determines q."""
    if valid:
        yield f"CCM-GE x{k} {t} {15 - len(n) // 2} x{n} x{p} x{a} => x{c}"
    elif p is not None and (t not in range(4, 17, 2) or len(n) // 2 not in range(7, 14)):
        yield f"CCM-GE x{k} {t} {max(15 - len(n) // 2, 0)} x{n} x{p} x{a} => fail"
    yield f"CCM-DV x{k} {t} x{n} x{a} x{c} => {'x' + p if valid else 'fail'}"

def cavp_records(path):
    """A bracketed line may set several lengths, and 00 stands for an empty string."""
    fields = {}
    for line in list(open(path)) + [""]:
        fields.update(re.findall(r"(\w+) = (\w+)", line))
        if not line.strip() and "CT" in fields:
            r, valid = fields, fields.pop("Result", "Pass") == "Pass"
            yield (r["Key"], int(r["Tlen"]), r["Nonce"], r["Payload"][:2 * int(r["Plen"])] if valid else None,
                   r["Adata"][:2 * int(r["Alen"])], fields.pop("CT"), valid)

def wycheproof_records(path):
    for g in json.load(open(path))["testGroups"]:
        for t in g["tests"]:
            yield t["key"], g["tagSize"] // 8, t["iv"], t["msg"], t["aad"], t["ct"] + t["tag"], t["result"] == "valid"

def acvp_records(path):
    """The files for ECMA-368 give the whole of B0 in place of the nonce."""
    for g in json.load(open(path))["testGroups"]:
        for t in g["tests"]:
            n = t["iv"][2:28] if "ECMA" in path else t["iv"]
            yield t["key"], g["tagLen"] // 8, n, t.get("pt"), t["aad"], t["ct"], t.get("testPassed", True)

def repeated(path):
    """Lines in which (s*n) stands for n copies of s."""
    return (re.sub(r"\((\w+)\*(\d+)\)", lambda m: m[1] * int(m[2]), l) for l in open(path).read().splitlines())

RECORDS = {"cavp": cavp_records, "wycheproof": wycheproof_records, "acvp": acvp_records}
FORMATS = {f"{s}-ccm": lambda p, f=f: (l for r in f(p) for l in ccm(*r)) for s, f in RECORDS.items()}
FORMATS["repeated"] = repeated
