import json, re
from Rfc8017 import boringssl

def records(path):
    """The records of a CAVP file for ECDSA, each with the curve and hash function of its section."""
    section, fields = [], {}
    for line in list(open(path)) + [""]:
        line = line.strip()
        if m := re.fullmatch(r"\[([PKB]-\d+)(?:,(.*))?\]", line):
            section = [m[1].replace("K-256", "secp256k1"), m[2]]
        elif m := re.fullmatch(r"(\w+) = (\w*).*", line):
            fields[m[1]] = m[2]
        elif not line and fields:
            yield *section, fields
            fields = {}

n = lambda s: int(s, 16)

def cavp_keypair(path):
    for curve, _, r in records(path):
        if "d" in r:
            yield f"public-{curve} {n(r['d'])} => {n(r['Qx'])} {n(r['Qy'])}"

def cavp_pkv(path):
    for curve, _, r in records(path):
        yield f"valid-{curve} {n(r['Qx'])} {n(r['Qy'])} => {int(r['Result'] == 'P')}"

def acvp_keys(path):
    for g in json.load(open(path))["testGroups"]:
        for t in g["tests"]:
            if "testPassed" in t:
                yield f"valid-{g['curve']} {n(t['qx'])} {n(t['qy'])} => {int(t['testPassed'])}"
            else:
                yield f"public-{g['curve']} {n(t['d'])} => {n(t['qx'])} {n(t['qy'])}"

NAMES = {"secp192r1": "P-192", "secp224r1": "P-224", "secp256r1": "P-256", "secp384r1": "P-384", "secp521r1": "P-521",
         "secp256k1": "secp256k1", "sect283k1": "K-283", "sect283r1": "B-283", "sect409k1": "K-409",
         "sect409r1": "B-409", "sect571k1": "K-571", "sect571r1": "B-571"}

def wycheproof_curves(path):
    """The parameters of the recommended curves, and for every curve that its base point has the order n."""
    for g in json.load(open(path))["testGroups"]:
        for t in g["tests"]:
            p, a, b, x, y, order = (n(t[k]) for k in ("p", "a", "b", "gx", "gy", "n"))
            if t["name"] in NAMES:
                yield f"curve-{NAMES[t['name']]} => {p} {t['h']} {order} {p + 1 - t['h'] * order} {a} {b} {x} {y}"
            yield f"valid {p} {a} {b} {x} {y} {order} {t['h']} {x} {y} => 1"

def compressed_points(path):
    for point, curve, x, y in re.findall(r"CURVE = (\w+)\nPOINT = (\w+)\nX = (\w+)\nY = (\w+)", open(path).read()):
        curve, t = NAMES[point.lower()], int(curve[:2]) - 2
        yield f"compress-{curve} {n(x)} {n(y)} => {n(x)} {t}"
        yield f"decompress-{curve} {n(x)} {t} => 1 {n(x)} {n(y)}"

def boringssl_ec(path):
    """Multiples of the base points, with 0, 0 for the point at infinity, and the smaller square root modulo odd primes."""
    for r in boringssl(path):
        if "N" in r:
            yield f"public-{r['Curve']} {n(r['N'])} => " + (f"{n(r['X'])} {n(r['Y'])}" if n(r["Y"]) else "fail")
        elif n(r["P"]) > 2:
            yield f"sqrt {n(r['P'])} {n(r['A']) % n(r['P'])} => {min(n(r['ModSqrt']), n(r['P']) - n(r['ModSqrt']))}" if "A" in r else \
                  f"sqrt {n(r['P'])} {n(r['NotModSquare'])} => fail"

def botan_sqrt(path):
    """Moduli that are even or fail Fermat's test are left out."""
    for r in boringssl(path):
        a, p, x = (int(r[k], 0) for k in ("Input", "Modulus", "Output"))
        if p % 2 and all(pow(b, p, p) == b % p for b in (2, 3, 5, 7)):
            yield f"sqrt {p} {a % p} => {min(x, p - x) if x >= 0 else 'fail'}"

FORMATS = {"botan-sqrt": lambda path: dict.fromkeys(botan_sqrt(path)), "boringssl-ec": lambda path: dict.fromkeys(boringssl_ec(path)), "cavp-ec-keypair": cavp_keypair, "cavp-ec-pkv": cavp_pkv, "acvp-ec-keys": acvp_keys,
           "wycheproof-curves": wycheproof_curves, "compressed-points": compressed_points}
