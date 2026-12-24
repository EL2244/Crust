import os, re

def records(path):
    """The records of a file of Botan or liboqs, or of all files in a folder. A file of liboqs is one record."""
    for f in sorted(os.scandir(path), key=lambda f: f.name) if os.path.isdir(path) else [path]:
        text = open(f).read()
        for part in [text] if os.fspath(f).endswith(".rsp") else text.split("\n\n"):
            if r := dict(re.findall(r"^(\w+) = *\"?([\w-]*)", part, re.M)):
                yield r | {"file": os.path.basename(f)}

def cases(path):
    """The same fields for every file: kind, identifier, n, height of one tree, key, seeds, message and signature."""
    for r in records(path):
        c = dict(valid="InvalidSignature" not in r, M=r.get("Msg", r.get("msg")),
                 sig=r.get("Signature", r.get("InvalidSignature", r.get("sm"))))
        if "sk" in r:
            name, h, d, bits = re.match(r"(XMSS(?:MT)?)-\w+?_(\d+)-?(\d*)_(\d+)", r["file"]).groups()
            n, skip = int(bits) // 4, 8 + (2 * -(-int(h) // 8) if d else 8)
            S, prf, root, seed = (r["sk"][skip + n * i:skip + n * (i + 1)] for i in range(4))
            c |= dict(name=name, height=int(h) // int(d or 1), layers=int(d or 1), PK=r["pk"], S=S, prf=prf, idx=0, skip=skip - 8)
        else:
            height, bits = r["Params"].split("_")[-2:]
            n, key = int(bits) // 4, r.get("PrivateKey")
            c |= dict(name="XMSS", height=int(height), layers=1, PK=r.get("PublicKey") or key[:8 + 2 * n], skip=8)
            if key:
                rest = key[8 + 2 * n:]
                c |= dict(idx=int(rest[:8], 16), prf=rest[8:8 + n], S=rest[8 + n:8 + 2 * n], legacy=rest[8 + 2 * n:] != "02")
        yield c | dict(oid=int(c["PK"][:8], 16), n=n, root=c["PK"][8:8 + n], seed=c["PK"][8 + n:])

def registered(path):
    for c in cases(path):
        if c["name"] == "XMSSMT" or c["oid"] <= 12:
            yield c | {"family": 1 + (c["oid"] - 1) // (8 if c["name"] == "XMSSMT" else 3)}

def verdict(c):
    return f"{c['name']}.verify x{c['sig']} x{c['M']} x{c['PK']} => b{int(c['valid'])}"

def first(c):
    """The part of the first signature that needs no tree."""
    r, ots = c["sig"][c["skip"]:][:c["n"]], c["sig"][c["skip"] + c["n"]:][:c["n"] * (c["n"] + 3)]
    return f"first {c['family']} x{c['S']} x{c['prf']} x{c['seed']} x{c['root']} x{c['M']} => x{r} x{ots}"

def verdicts(path):
    for c in registered(path):
        yield verdict(c)
        if "S" in c and c["idx"] == 0 and not c.get("legacy"):
            yield first(c)

def trees(path, keep):
    """Key pairs and signatures, where the trees can be built."""
    for c in registered(path):
        if keep(c) and c.get("legacy"):
            yield (f"XMSS_sign {c['oid']} {c['idx']} x{c['S']} x{c['prf']} x{c['root']} x{c['seed']} x{c['M']} => "
                   f"{c['idx'] + 1} x{c['sig']}")
        elif keep(c):
            op = f"{c['name']}.derived {c['oid']} {c['family']} x{c['S']} x{c['prf']} x{c['seed']}"
            yield f"{op} => x{c['PK']}"
            if c["sig"] is not None:
                yield f"{op} {c['idx']} x{c['root']} x{c['M']} => x{c['sig']}"

FORMATS = {"xmss-verdicts": verdicts, "xmss-low-trees": lambda p: trees(p, lambda c: c["height"] < 10),
           "xmss-trees": lambda p: trees(p, lambda c: c["height"] == 10 and c["family"] != 4)}
