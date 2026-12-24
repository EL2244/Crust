import hashlib, json

def fastcrypto(path):
    d = json.load(open(path))
    for v in d["hash"]:
        digest = hashlib.sha512(v["input"].encode()).hexdigest()
        yield f"ristretto255-derive x{digest} => x{v['point']}"
        yield f"ristretto255-scalar-uniform x{digest} => x{v['scalar']}"
    for v in d["near"]:
        for i in range(v["first"], v["last"] + 1):
            s = "x" + ({"0": 0, "p": 2**255 - 19, "2^256 - 1": 2**256 - 1}[v["base"]] + i).to_bytes(32, "little").hex()
            yield f"ristretto255-decode {s} => {s if i in v['valid'] else 'fail'}"

def circl(path):
    """P is kG, and k is given without reduction."""
    l, G = 2**446 - 13818066809895115352007386748515426880336692474882178609894547503885, "x" + "66" * 28 + "33" * 28
    for v in json.load(open(path))["vectors"]:
        k = int.from_bytes(bytes.fromhex(v["k"]), "little") % l
        yield f"decaf448-multi {k} {G} 0 {G} => x{v['kG']}"
        yield f"decaf448-multi {k} x{v['kG']} 0 {G} => x{v['kP']}"

FORMATS = {"ristretto-fastcrypto": fastcrypto, "decaf-circl": circl}
