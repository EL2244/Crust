import json, os
from common import rsp

# A record gives the variant, 1 for the inverse transformation as the designated cipher function, the KEK, the
# plaintext, the ciphertext, and the results of wrapping and unwrapping: True, False for a refusal, or None if untested.

def cavp(path):
    name = os.path.basename(path)
    for r in rsp(path):
        results = (True, None) if "_AE_" in name else (None, "FAIL" not in r)
        yield name.split("_")[0], name.count("inv"), r["K"], r.get("P"), r["C"], *results

def acvp(path):
    file = json.load(open(path))
    for g in file["testGroups"]:
        for t in g["tests"]:
            results = (True, None) if g["direction"] == "encrypt" else (None, t["testPassed"])
            yield file["algorithm"][9:], int(g["kwCipher"] == "inverse"), t["key"], t["pt"], t["ct"], *results

def wycheproof(path):
    """One semiblock of key data, which these files call acceptable for KW, is refused in both directions."""
    file = json.load(open(path))
    variant = {"AES-WRAP": "KW", "AES-KWP": "KWP"}[file["algorithm"]]
    for g in file["testGroups"]:
        for t in g["tests"]:
            valid, refused = t["result"] == "valid", {"WrongDataSize", "ShortKey", "EmptyKey"} & set(t["flags"])
            yield variant, 0, t["key"], t["msg"], t["ct"], valid or (False if refused else None), valid

def botan(path):
    for r in rsp(path):
        yield "KWP", 0, r["Key"], r["Input"], r["Output"], True, True

def lines(records, ops):
    def convert(path):
        for variant, inv, k, p, c, *results in records(path):
            for these, result, a, b in zip(ops(variant, inv), results, (p, c), (c, p)):
                if result is not None:
                    yield from (f"{op} x{k} x{a} => {'x' + b if result else 'fail'}" for op in these)
    return convert

nist = lambda variant, inv: ([f"{variant}-AE {inv}"], [f"{variant}-AD {inv}"])
# The RFCs have only the forward transformation.
rfc = lambda variant, inv: ([], []) if inv else {"KW": (["wrap", "wrapIndexed"], ["unwrap", "unwrapIndexed"]),
                                                 "KWP": (["extendedWrap"], ["extendedUnwrap"])}[variant]

FORMATS = {f"{source.__name__}-kw{suffix}": lines(source, ops)
           for source in (cavp, acvp, wycheproof, botan) for suffix, ops in (("", nist), ("-rfc", rfc))}
