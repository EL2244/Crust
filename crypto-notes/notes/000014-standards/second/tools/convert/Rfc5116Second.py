import json
from common import rsp
from Sp80038cSecond import READERS

def aead(first, k, t, n, p, a, c, valid):
    """A vector of GCM (first = 1) or CCM (first = 3) with a tag of 16 octets. Nonces of other lengths are refused."""
    if t == 16 and len(k) in (32, 64):
        head, ours = f"{first + len(k) // 64} x{k} x{n}", len(n) == 24
        if valid:
            yield f"aead-encrypt {head} x{p} x{a} => {'x' + c if ours else 'fail'}"
        yield f"aead-decrypt {head} x{a} x{c} => {'x' + p if valid and ours else 'fail'}"

def cavp_gcm(path):
    for r in rsp(path):
        yield r["Key"], int(r["Taglen"]) // 8, r["IV"], r.get("PT"), r["AAD"], r["CT"] + r["Tag"], "FAIL" not in r

def acvp_gcm(path):
    for g in json.load(open(path))["testGroups"]:
        for t in g["tests"]:
            yield t["key"], g["tagLen"] // 8, t["iv"], t.get("pt"), t["aad"], t["ct"] + t["tag"], t.get("testPassed", True)

GCM = {"cavp": cavp_gcm, "acvp": acvp_gcm, "wycheproof": READERS["wycheproof"]}
FORMATS = {f"second-aead-{mode}-{name}": lambda path, read=read, first=first: [l for r in read(path) for l in aead(first, *r)]
           for mode, first, readers in (("gcm", 1, GCM), ("ccm", 3, READERS)) for name, read in readers.items()}
