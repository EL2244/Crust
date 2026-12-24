import json, re
from Fips204 import boringssl_mldsa

ARC = {"SHA2-256": 1, "SHA2-384": 2, "SHA2-512": 3, "SHA2-224": 4, "SHA2-512/224": 5, "SHA2-512/256": 6, "SHA3-224": 7,
       "SHA3-256": 8, "SHA3-384": 9, "SHA3-512": 10, "SHAKE-128": 11, "SHAKE-256": 12}
ZERO = "x" + "00" * 32

def tests(path):
    for group in json.load(open(path))["testGroups"]:
        for t in group["tests"]:
            yield group, {k: "x" + v.lower() if isinstance(v, str) and re.fullmatch("[0-9a-fA-F]*", v) else v
                          for k, v in {**group, **t}.items()}

def acvp(path):
    for g, t in tests(path):
        p = "second." + g["parameterSet"]
        if "signature" not in t:
            yield p, f"{p}.KeyGen_internal {t['seed']} => {t['pk']} {t['sk']}"
            continue
        op = "_mu" if g["externalMu"] else "_internal" if g["signatureInterface"] == "internal" else ""
        pre, arc = ("Hash", f" {ARC[t['hashAlg']]}") if g["preHash"] == "preHash" else ("", "")
        m, ctx = t["mu"] if g["externalMu"] else t["message"], "" if op else " " + t["context"]
        if "testPassed" in t:
            yield (p, op, arc, t["reason"]), f"{p}.{pre}Verify{op} {t['pk']} {m} {t['signature']}{ctx}{arc} => {int(t['testPassed'])}"
        else:
            sk = t["seed"] if g.get("keyFormat") == "seed" else t["sk"]
            yield (p, op, arc), f"{p}.{pre}Sign{op} {sk} {m}{ctx}{arc} {t.get('rnd', ZERO if op else 0)} => {t['signature']}"

def wycheproof(path):
    p = "second.ML-DSA-" + re.search(r"mldsa_(\d+)", path)[1]
    for g, t in tests(path):
        kind, valid, ctx = (t["result"], tuple(t["flags"])), t["result"] == "valid", t.get("ctx", "x")
        if g["type"] == "MlDsaVerify":
            yield kind, f"{p}.Verify {t['publicKey']} {t['msg']} {t['sig']} {ctx} => {int(valid)}"
        # The standard does not refuse a private key with coefficients out of range.
        elif "InvalidPrivateKey" not in t["flags"]:
            sk, sig = t.get("privateKey", t.get("privateSeed")), t["sig"] if valid else "fail"
            if "msg" in t:
                yield kind, f"{p}.Sign {sk} {t['msg']} {ctx} {t.get('rnd', 0)} => {sig}"
            if "mu" in t:
                yield (kind, "mu"), f"{p}.Sign_mu {sk} {t['mu']} {t.get('rnd', ZERO)} => {sig}"

def kat(path):
    p = "second.ML-DSA-" + re.search(r"_(\d+)_", path)[1]
    for record in open(path).read().split("count = ")[1:]:
        r = {k: "x" + v.lower() for k, v in re.findall(r"(\w+) = (\w*)", record)}
        sig = r["sm"][:len(r["sm"]) - len(r["msg"]) + 1]
        yield f"{p}.KeyGen {r['xi']} => {r['pk']} {r['sk']}"
        yield f"{p}.Sign {r['sk']} {r['msg']} {r['ctx']} 0 => {sig}"
        yield f"{p}.Verify {r['pk']} {r['msg']} {sig} {r['ctx']} => 1"

def every(cases):
    return lambda path: (line for _, line in cases(path))

FORMATS = {"acvp-mldsa-second": every(acvp), "wycheproof-mldsa-second": every(wycheproof), "kat-mldsa-second": kat,
           "boringssl-mldsa-second": lambda path: ("second." + line for line in boringssl_mldsa(path)),
           "lines-mldsa-second": lambda path: ("second." + line for line in open(path).read().splitlines())}
