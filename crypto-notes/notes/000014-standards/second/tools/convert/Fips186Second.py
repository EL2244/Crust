import json
import Fips186

HASHES = ["SHA-1", "SHA2-224", "SHA2-256", "SHA2-384", "SHA2-512", "SHA2-512/224", "SHA2-512/256",
          "SHA3-224", "SHA3-256", "SHA3-384", "SHA3-512"]
CURVES = ["P-192", "P-224", "P-256", "P-384", "P-521", "W-25519", "W-448", "secp256k1",
          "K-163", "K-233", "K-283", "K-409", "K-571", "B-163", "B-233", "B-283", "B-409", "B-571"]
ARC = {"SHA2-256": 1, "SHA2-384": 2, "SHA2-512": 3, "SHA2-224": 4, "SHA2-512/224": 5, "SHA2-512/256": 6,
       "SHA3-224": 7, "SHA3-256": 8, "SHA3-384": 9, "SHA3-512": 10}
STRENGTH = {2048: 112, 3072: 128, 4096: 128}
n = lambda x: int(x, 16)
bits = lambda x, k: f"b{x:0{k}b}"

def number(name):
    name = name.upper().replace("SHAKE-", "SHAKE")
    if name.startswith("SHA-") and name != "SHA-1":
        name = "SHA2-" + name[4:]
    return int(name[5:]) if name.startswith("SHAKE") else HASHES.index(name)

def groups(path, first=None):
    """Messages that are randomized by SP 800-106 are left out."""
    for g in json.load(open(path))["testGroups"]:
        if not g.get("conformance"):
            for t in g["tests"][:first]:
                yield g, t

def keygen(path):
    for g, t in groups(path):
        L, e, p, q, kind = g["modulo"] // 2, n(t["e"]), n(t["p"]), n(t.get("q") or "0"), g["randPQ"].removesuffix("Aux")
        a, b = g.get("pMod8", 0), g.get("qMod8", 0)
        if not t.get("testPassed", True):
            # The refused number is followed by one that a passing test with the same exponent accepts.
            for P, Q in [(n(u["p"]), n(u["q"])) for u in g["tests"] if u["testPassed"] and u["e"] == t["e"]][:1]:
                yield f"probable {L} {e} 0 0 0 1 {p} 4 2 {q} 4 {Q} 4 => {p} {Q}" if q else \
                      f"probable {L} {e} 0 0 0 2 {p} 4 {P} 4 1 {Q} 4 => {P} {Q}"
            continue
        seed = lambda: f"{number(g['hashAlg'])} {g['hashAlg'][-3:]} x{t['seed']}"
        s, lengths = STRENGTH[2 * L], " ".join(map(str, t.get("bitlens", [])))
        if kind in ("provable", "B.3.2"):
            yield f"provable {seed()} {L} {e} {s} => {p} {q}"
        elif kind in ("provableWithProvable", "B.3.4"):
            yield f"provableWithConditions {seed()} {L} {e} {s} {lengths} => {p} {q}"
        elif kind in ("probableWithProvable", "B.3.5"):
            yield f"probableWithProvable {seed()} {L} {e} {s} {a} {b} {lengths} 0 1 {n(t['xP'])} 1 1 {n(t['xQ'])} => {p} {q}"
        elif kind in ("probableWithProbable", "B.3.6"):
            x = [n(t[k]) for k in ("xP1", "xP2", "xQ1", "xQ2", "xP", "xQ")]
            yield f"probableWithProbable {L} {e} {a} {b} {lengths} 0 {x[0]} {x[1]} 1 {x[2]} {x[3]} 1 {x[4]} 1 1 {x[5]} => {p} {q}"
        else:
            yield f"probable {L} {e} {a} {b} 0 1 {p} 4 1 {q} 4 => {p} {q}"
        yield f"crt-exponents {L} {e} {p} {q} => 1 {n(t['dmp1'])} {n(t['dmq1'])} {n(t['iqmp'])}"

def rsa(path):
    for g, t in groups(path):
        H, key, valid = number(g["hashAlg"]), f"{n(g['n'])} {n(g['e'])}", int(t.get("testPassed", True))
        both = f"x{t['message']} x{t['signature']} {key} => {valid}"
        if g["sigType"] != "pss":
            yield f"pkcs-verify {H} {ARC[g['hashAlg']]} {both}"
            continue
        mask = 0 if g["maskFunction"] == "mgf1" else number(g["maskFunction"])
        yield f"pss-verify {H} {mask} {g['saltLen']} {both}"
        if g["modulo"] == 2048:
            yield f"pss-verify-any {H} {mask} {both}"

def ecdsa(path):
    for g, t in groups(path, 1 if "Gen" in path else None):
        c = CURVES.index(g["curve"])
        if "hashAlg" not in g:
            d, size = n(t["d"]), {"K-233": 232, "K-283": 281, "K-409": 407, "K-571": 570, "B-283": 282, "B-571": 570}.get(
                g["curve"], int(g["curve"][2:]))
            yield f"keyByRejection {c} {bits(d - 1, size)} => {d} {n(t['qx'])} {n(t['qy'])}"
            yield f"keyByReduction {c} 64 {bits(d - 1, size + 64)} => {d} {n(t['qx'])} {n(t['qy'])}"
            continue
        H, r, s = number(g["hashAlg"]), n(t["r"]), n(t["s"])
        if "testPassed" in t:
            yield f"ecdsa-verify {c} {H} x{t['message']} {r} {s} {n(t['qx'])} {n(t['qy'])} => {int(t['testPassed'])}"
        elif "Det" in path:
            yield f"ecdsa-deterministic {c} {H} x{t['message']} {n(g['d'])} => {r} {s}"
        else:
            yield f"ecdsa-sign {c} {H} x{t['message']} {n(g['d'])} 1 {n(t['k'])} => {r} {s}"

def eddsa(path):
    for g, t in groups(path):
        name = g["curve"].replace("ED-", "Ed") + "ph" * g.get("preHash", False)
        if "signature" not in t:
            if t.get("testPassed", True):
                yield f"{name}-key x x{t['d']} => x{t['d']} x{t['q']}"
            else:
                yield f"{name}-decode x x{t['q']} => fail"
        elif "testPassed" in t:
            yield f"{name}-verify x x{t['q']} x{t['message']} x{t['signature']} => b{str(int(t['testPassed'])) * 2}"
        else:
            yield f"{name}-sign x{t['context']} x{g['d']} x{g['q']} x{t['message']} => x{t['signature']}"
            yield f"{name}-verify x{t['context']} x{g['q']} x{t['message']} x{t['signature']} => b11"

def wycheproof(path):
    data = json.load(open(path))
    for g in data["testGroups"]:
        for t in g["tests"]:
            valid = int(t["result"] == "valid")
            if g["type"] == "PrimalityTest":
                w = int.from_bytes(bytes.fromhex(t["value"]), "big", signed=True)
                if w > 100 and w % 2:
                    yield f"method 1000 0 {2 if valid else 40} 0 {w} => {valid}"
                    yield f"method 0 1 {1 if valid else 10} 1 {w} => {valid}"
            elif t["result"] == "acceptable":
                continue
            elif g["type"] == "EddsaVerify":
                name = {"edwards25519": "Ed25519", "edwards448": "Ed448"}[g["publicKey"]["curve"]]
                yield f"{name}-verify x x{g['publicKey']['pk']} x{t['msg']} x{t['sig']} => b{str(valid) * 2}"
            elif g["type"] == "EcdsaP1363Verify":
                k, half = g["publicKey"], len(t["sig"]) // 2
                c = CURVES.index({"secp256k1": "secp256k1"}.get(k["curve"], "P-" + k["curve"][4:7]))
                if half == (k["keySize"] + 7) // 8 * 2:
                    yield f"ecdsa-verify {c} {number(g['sha'])} x{t['msg']} {n(t['sig'][:half])} {n(t['sig'][half:])} " \
                          f"{n(k['wx'])} {n(k['wy'])} => {valid}"
            else:
                both = f"x{t['msg']} x{t['sig']} {n(g['publicKey']['modulus'])} {n(g['publicKey']['publicExponent'])} => {valid}"
                H = number(g["sha"])
                if "sLen" in g:
                    yield f"pss-verify {H} {0 if g['mgf'] == 'MGF1' else number(g['mgf'])} {g['sLen']} {both}"
                else:
                    yield f"pkcs-verify {H} {ARC[HASHES[H]]} {both}"

def renamed(format):
    """The lines for the first text whose operation has the same form here. A test takes odd numbers."""
    def lines(path):
        for line in Fips186.FORMATS[format](path):
            op, *args = line.split()
            if op == "test":
                del args[-2]
                op *= int(args[-3]) % 2
            if op := {"inverse": "inverse", "Jacobi": "jacobi", "Lucas": "lucas", "test": "method"}.get(op):
                yield " ".join([op, *args])
    return lines

FORMATS = {"fips186-second-candidates": renamed("fips186-cctv-candidates"),
           "fips186-second-numbers": renamed("fips186-boringssl-numbers"), "fips186-second-botan": renamed("fips186-botan"),
           "fips186-second-keygen-parts": keygen, "fips186-second-rsa": rsa, "fips186-second-ecdsa-first": ecdsa,
           "fips186-second-eddsa": eddsa, "fips186-second-wycheproof": wycheproof}
