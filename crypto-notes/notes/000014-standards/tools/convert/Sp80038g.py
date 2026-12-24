import json

def both(mode, key, tweak, parameters, x, y):
    show = lambda s: " ".join(map(str, s))
    yield f"{mode}.Encrypt x{key} x{tweak} {show(parameters)} {show(x)} => {show(y)}"
    yield f"{mode}.Decrypt x{key} x{tweak} {show(parameters)} {show(y)} => {show(x)}"

def widest(radix):
    """The parameters of FF1 that admit the most inputs."""
    return radix, next(n for n in range(2, 8) if radix**n >= 100), 2**32 - 1, 2**32 - 1

def acvp(path):
    for g in json.load(open(path))["testGroups"]:
        for t in g["tests"]:
            x, y = ([g["alphabet"].index(c) for c in t[s]] for s in ("pt", "ct"))
            yield from both("FF1", t["key"], t["tweak"], widest(g["radix"]), x, y)

def wycheproof(path):
    """A character outside the alphabet becomes -1. A key of another length is no key of AES, so those cases are
    left out."""
    for g in json.load(open(path))["testGroups"]:
        for t in g["tests"] if g["keySize"] in (128, 192, 256) else []:
            x, y = ([g["alphabet"].find(c) for c in t[s]] if "alphabet" in g else t[s] for s in ("msg", "ct"))
            lines = both("FF1", t["key"], t["tweak"], widest(g["radix"]), x, y if t["result"] == "valid" else ["fail"])
            yield from lines if t["result"] == "valid" else [next(lines)]

FORMATS = {"acvp-ff1": acvp, "wycheproof-ff1": wycheproof}
