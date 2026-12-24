import json

def both(key, tweak, radix, minlen, p, c, valid=True):
    head = f"x{key} x{tweak} {radix} {minlen} {2**32 - 1} {2**32 - 1}"
    words = lambda s: " ".join(map(str, s))
    yield f"second.FF1.Encrypt {head} {words(p)} => {words(c) if valid else 'fail'}"
    if valid:
        yield f"second.FF1.Decrypt {head} {words(c)} => {words(p)}"

def least(radix):
    return next(n for n in range(2, 8) if radix ** n >= 100)

def acvp(path):
    for g in json.load(open(path))["testGroups"]:
        for t in g["tests"]:
            p, c = ([g["alphabet"].index(a) for a in t[s]] for s in ("pt", "ct"))
            yield from both(t["key"], t["tweak"], g["radix"], least(g["radix"]), p, c)

def wycheproof(path):
    for g in json.load(open(path))["testGroups"]:
        for t in g["tests"]:
            yield from both(t["key"], t["tweak"], g["radix"], least(g["radix"]), t["msg"], t["ct"], t["result"] == "valid")

def lines(path):
    return ["second." + line for line in open(path).read().splitlines() if line.startswith("FF")]

FORMATS = {"second-ff1-acvp": acvp, "second-ff1-wycheproof": wycheproof, "second-ff-lines": lines}
