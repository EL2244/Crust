import json
from common import rsp

def gcm(k, t, iv, p, a, c, tag, valid):
    if valid:
        yield f"GCM-AE x{k} {t} x{iv} x{p} x{a} => x{c} x{tag}"
    yield f"GCM-AD x{k} {t} x{iv} x{c} x{a} x{tag} => {'x' + p if valid else 'fail'}"

def cavp_gcm(path, keep=lambda n, r: True):
    for n, r in enumerate(rsp(path)):
        if keep(n, r):
            yield from gcm(*(r.get(f) for f in ("Key", "Taglen", "IV", "PT", "AAD", "CT", "Tag")), "FAIL" not in r)

def wycheproof_gcm(path):
    for g in json.load(open(path))["testGroups"]:
        for t in g["tests"]:
            k, n, iv, m, tag, valid = t["key"], g["tagSize"], t["iv"], t["msg"], t["tag"], t["result"] == "valid"
            if "ct" in t:
                yield from gcm(k, n, iv, m, t["aad"], t["ct"], tag, valid)
                continue
            if valid:
                yield f"GMAC x{k} {n} x{iv} x{m} => x{tag}"
            yield f"GMAC-verify x{k} {n} x{iv} x{m} x{tag} => b{int(valid)}"

FORMATS = {"cavp-gcm": cavp_gcm, "wycheproof-gcm": wycheproof_gcm,
           # One record of 121, which meets each length of IV, plaintext, AAD and tag.
           "cavp-gcm-first": lambda path: cavp_gcm(path, lambda n, r: n % 121 == 0)}
