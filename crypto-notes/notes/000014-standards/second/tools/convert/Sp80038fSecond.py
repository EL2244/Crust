import json
from common import rsp

def lines(rfc, padded, inverse, k, p, c, valid):
    """One record for SP 800-38F, or for the RFCs, which use the forward transformation only. A record without
    a ciphertext is a plaintext that cannot be wrapped."""
    if not rfc:
        name = "KWP" if padded else "KW"
        pairs = [(f"{name}-AE {inverse}", f"{name}-AD {inverse}")]
    elif inverse:
        return
    else:
        pairs = [("wrap-pad", "unwrap-pad")] if padded else [("wrap", "unwrap"), ("Indexed.wrap", "Indexed.unwrap")]
    for wrap, unwrap in pairs:
        if valid or not c:
            yield f"second.{wrap} x{k} x{p} => {'x' + c if valid else 'fail'}"
        yield f"second.{unwrap} x{k} x{c} => {'x' + p if valid else 'fail'}"

def cavp(rfc, path, every=1):
    for n, r in enumerate(rsp(path)):
        if n % every == 0:
            yield from lines(rfc, "KWP_" in path, int("_inv" in path), r["K"], r.get("P"), r["C"], "FAIL" not in r)

def botan(rfc, path):
    for r in rsp(path):
        yield from lines(rfc, True, 0, r["Key"], r["Input"], r["Output"], True)

def groups(rfc, path):
    """ACVP and Wycheproof. Wycheproof's acceptable cases wrap one semiblock, which none of the documents defines."""
    data = json.load(open(path))
    for g in data["testGroups"]:
        for t in g["tests"]:
            yield from lines(rfc, "KWP" in data["algorithm"], int(g.get("kwCipher") == "inverse"), t["key"],
                             t.get("pt", t.get("msg")), t["ct"], t.get("testPassed", t.get("result") == "valid"))

FORMATS = {f"second-{name}-{doc}": (lambda path, f=f, rfc=doc == "rfc": f(rfc, path))
           for doc in ("sp", "rfc")
           for name, f in (("cavp", cavp), ("cavp-few", lambda rfc, path: cavp(rfc, path, 101)),
                           ("botan", botan), ("json", groups))}
