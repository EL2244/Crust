import json
from common import rsp
from Sp80038c import RECORDS

def aead(ids, records):
    """The records with a key of 16 or 32 octets and a tag of 16. Those with a nonce of another length than 12
    octets are refused."""
    for k, t, n, p, a, c, valid in records:
        if len(k) // 2 in ids and t == 16:
            head, valid = f"{ids[len(k) // 2]} x{k} x{n}", valid and len(n) == 24
            if valid or p is not None and len(n) != 24:
                yield f"aead-encrypt {head} x{p} x{a} => {'x' + c if valid else 'fail'}"
            yield f"aead-decrypt {head} x{a} x{c} => {'x' + p if valid else 'fail'}"

def cavp_gcm(path):
    for r in rsp(path):
        valid = "FAIL" not in r
        yield (r["Key"], int(r["Taglen"]) // 8, r["IV"], r["PT"] if valid else None, r["AAD"], r["CT"] + r["Tag"], valid)

def acvp_gcm(path):
    for g in json.load(open(path))["testGroups"]:
        for t in g["tests"]:
            yield t["key"], g["tagLen"] // 8, t["iv"], t["pt"], t["aad"], t["ct"] + t["tag"], t["testPassed"]

GCM, CCM = {16: 1, 32: 2}, {16: 3, 32: 4}
FORMATS = {f"{s}-aead-ccm": lambda p, f=f: aead(CCM, f(p)) for s, f in RECORDS.items()}
FORMATS |= {"cavp-aead-gcm": lambda p: aead(GCM, cavp_gcm(p)), "acvp-aead-gcm": lambda p: aead(GCM, acvp_gcm(p)),
            "wycheproof-aead-gcm": lambda p: aead(GCM, RECORDS["wycheproof"](p))}
