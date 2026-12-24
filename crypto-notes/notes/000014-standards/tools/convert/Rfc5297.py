import json, re

def records(path):
    """The records of a file of cryptography_vectors, whose fields may be absent."""
    for text in re.split(r"^COUNT", open(path).read(), flags=re.M)[1:]:
        yield dict(re.findall(r"^(\w+) = *(\w*)", text, re.M))

def botan(path):
    """The records of a file of Botan, each with the title of its section. A record ends with Out."""
    title, r = "", {}
    for line in open(path):
        if m := re.fullmatch(r"\[(.*)\]", line.strip()):
            title = m[1]
        elif m := re.fullmatch(r"(\w+) *= *([\w,]*)", line.strip()):
            r[m[1]] = m[2].lower()
            if m[1] == "Out":
                yield title, r
                r = {}

def botan_siv(path):
    """AD is one string, also if it is empty, and a nonce follows it. ADs is a list."""
    for _, r in botan(path):
        ad = [r["AD"], *filter(None, [r.get("Nonce")])] if "AD" in r else filter(None, r["ADs"].split(","))
        yield from siv(r["Key"], r["In"], r["Out"], list(ad))

def tests(path):
    return (t for g in json.load(open(path))["testGroups"] for t in g["tests"])

def rooterberg(path):
    return json.load(open(path))["tests"]

def siv(k, p, z, ad, valid=True):
    ad = "".join(f" x{a}" for a in ad)
    if valid:
        yield f"SIV-ENCRYPT x{k} x{p}{ad} => x{z}"
    yield f"SIV-DECRYPT x{k} x{z}{ad} => {'x' + p if valid else 'fail'}"

def aead(id, k, n, p, a, c, valid=True):
    if valid:
        yield f"aead-encrypt {id} x{k} x{n} x{p} x{a} => x{c}"
    yield f"aead-decrypt {id} x{k} x{n} x{a} x{c} => {'x' + p if valid else 'fail'}"

IDS = {64: 15, 96: 16, 128: 17}
FORMATS = {
    "rooterberg-siv": lambda p: (l for t in rooterberg(p) for l in siv(
        t["key"], t["msg"], t.get("tag", "") + t["ct"], [t[f] for f in ("aad", "iv") if f in t], t["valid"])),
    "botan-siv": botan_siv,
    "openssl-siv": lambda p: (l for r in records(p) for l in siv(
        r["Key"], r["Plaintext"], r["Tag"] + r["Ciphertext"], [r[f] for f in r if f.startswith("AAD")])),
    "wycheproof-siv": lambda p: (l for t in tests(p) for l in siv(
        t["key"], t["msg"], t["ct"], [t["aad"]], t["result"] == "valid")),
    "wycheproof-aead-siv": lambda p: (l for t in tests(p) for l in aead(
        IDS[len(t["key"])], t["key"], t["iv"], t["msg"], t["aad"], t["tag"] + t["ct"], t["result"] == "valid"))}
