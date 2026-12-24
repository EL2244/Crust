"""Vectors for GCM with nonces of 96 bits, on which GCM-ACPKM with one section and c = 32 is GCM."""
import json, re

def gcm(k, n, p, a, c, t, valid):
    if len(n) == 24:
        head = f"0 x{k} {128 * (len(c) // 32 + 1)} 32"
        if valid:
            yield f"GCM-ACPKM-encrypt {head} {4 * len(t)} x{n} x{p} x{a} => x{c}{t}"
        yield f"GCM-ACPKM-decrypt {head} x{n} x{a} x{c} x{t} => {'x' + p if valid else 'fail 3'}"

def wycheproof(path):
    for g in json.load(open(path))["testGroups"]:
        for t in g["tests"]:
            yield t["key"], t["iv"], t["msg"], t["aad"], t["ct"], t["tag"], t["result"] == "valid"

def cavp(path):
    for part in open(path).read().split("Count")[1::5]:
        r = dict(re.findall(r"^(\w+) = *(\w*)", part, re.M))
        yield r["Key"], r["IV"], r.get("PT"), r["AAD"], r["CT"], r["Tag"], "FAIL" not in part

FORMATS = {f"second-acpkm-{read.__name__}": lambda path, read=read: [l for r in read(path) for l in gcm(*r)]
           for read in (wycheproof, cavp)}
