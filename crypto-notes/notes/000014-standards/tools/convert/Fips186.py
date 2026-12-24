import json, re
import Rfc8017, Rfc8032
from common import rsp
from Rfc8017 import boringssl, name, parts
from Sp800186 import NAMES

n = lambda h: int(h, 16)
groups = lambda path: json.load(open(path))["testGroups"]
ARCS = {"SHA-256": 1, "SHA-384": 2, "SHA-512": 3, "SHA-224": 4, "SHA-512/224": 5, "SHA-512/256": 6,
        "SHA3-224": 7, "SHA3-256": 8, "SHA3-384": 9, "SHA3-512": 10}
LENGTHS = lambda h: {"SHA-1": 20, "SHAKE128": 32, "SHAKE256": 64}.get(h) or int(h[-3:]) // 8

def oid(h):
    return "6 1 3 14 3 2 26" if h == "SHA-1" else f"9 2 16 840 1 101 3 4 2 {ARCS[h]}"

def rsa(format):
    """The signatures among the vectors of RFC 8017. A salt longer than the hash value is refused."""
    def lines(path):
        for line in Rfc8017.FORMATS[format](path):
            op, *args = line.split()
            if m := re.fullmatch(r"RSASSA-PSS-(\w+)-(?:MGF1-(\S+)-\2|SHAKE(\d+)-(\S+))", op):
                h, long = m[2] or m[4], int(args[0]) > LENGTHS(m[2] or m[4])
                args[-1:] = [args[-1]] if not long else ["0"] if m[1] == "VERIFY" else ["fail", "fail"]
                yield f"PSS-{m[1].lower()}-{h} {m[3] or 0} {' '.join(args)}"
            elif (m := re.fullmatch(r"RSASSA-PKCS1-V1_5-VERIFY-\w+-(SHA\S+)", op)) and args[-1] != "fail":
                yield f"PKCS1-verify-{m[1]} {oid(m[1])} {' '.join(args)} {args[-1]}"
    return lines

def acvp_rsa_keys(path):
    """The seeds have twice 112 or 128 bits, the strengths of SP 800-57 for these lengths."""
    for g in groups(path):
        nlen, method, residues = g["modulo"], g["randPQ"], f"{g.get('pMod8', 0)} {g.get('qMod8', 0)}"
        for t in g["tests"]:
            e, p, q, strength = n(t["e"]), n(t["p"]), n(t["q"] or "0"), 112 if nlen < 3072 else 128
            lengths, seeded = " ".join(map(str, t.get("bitlens", []))), f"{name(g.get('hashAlg', ''))} x{t.get('seed')}"
            if not t.get("testPassed", True):
                last = 2 ** (nlen // 2) - 1  # composite, so that the search ends
                yield f"probableQ 4 {nlen} {e} 0 {p} 2 {q} {last} {10 * nlen - 2} 0 => fail" if q else \
                      f"probableP 4 {nlen} {e} 0 2 {p} {last} {5 * nlen - 2} 0 => fail"
                continue
            yield {
                "provable": lambda: f"provablePrimes-{seeded} {nlen} {e} {strength}",
                "probable": lambda: f"probablePrimes 4 {nlen} {e} {residues} 1 {p} 1 {q}",
                "provableWithProvableAux": lambda: f"provableWithProvable-{seeded} {nlen} {e} {strength} {lengths}",
                "probableWithProvableAux": lambda: f"probableWithProvable-{seeded} 4 {nlen} {e} {strength} {residues} "
                                                   f"{lengths} 1 {n(t['xP'])} 1 1 {n(t['xQ'])}",
                "probableWithProbableAux": lambda: f"probableWithProbable 8 4 {nlen} {e} {residues} {lengths} "
                    f"{n(t['xP1'])} {n(t['xP2'])} 1 {n(t['xP'])} 1 {n(t['xQ1'])} 1 {n(t['xQ2'])} 1 1 {n(t['xQ'])}",
            }[{"B.3.2": "provable", "B.3.3": "probable", "B.3.4": "provableWithProvableAux",
               "B.3.5": "probableWithProvableAux", "B.3.6": "probableWithProbableAux"}.get(method, method)]() + f" => {p} {q}"
            if t.get("dmp1"):
                yield f"crt {nlen} {e} {p} {q} => 1 {n(t['n'])} {n(t['dmp1'])} {n(t['dmq1'])} {n(t['iqmp'])}"

def acvp_ecdsa(path):
    """Groups with the randomized hashing of SP 800-106 are left out."""
    file = json.load(open(path))
    for g in file["testGroups"]:
        for t in g["tests"] * ("conformance" not in g):
            if file["mode"] == "keyGen":
                bits = {"K-233": 232, "K-283": 281, "K-409": 407, "K-571": 570, "B-283": 282, "B-571": 570}
                l, d = bits.get(g["curve"], int(g["curve"][2:])), n(t["d"])
                key = f"{d - 1} => {d} {n(t['qx'])} {n(t['qy'])}"
                yield f"keyPairExtraBits-{g['curve']} 64 {l + 64} {key}" if "extra" in g["secretGenerationMode"] else \
                      f"keyPairRejection-{g['curve']} {key}"
                continue
            tail, rs = f"{name(g['hashAlg'])}-{g['curve']} x{t['message']}", f"{n(t['r'])} {n(t['s'])}"
            if file["algorithm"] == "DetECDSA":
                yield f"ECDSA-deterministic-{tail} {n(g['d'])} => {rs}"
            elif "k" in t:
                yield f"ECDSA-sign-{tail} {n(g['d'])} 1 {n(t['k'])} => {rs}"
            else:
                yield f"ECDSA-verify-{tail} {rs} {n(t['qx'])} {n(t['qy'])} => {int(t['testPassed'])}"

def cavp_ecdsa(path):
    text = re.sub(r"\[([PKB])-(\d+)(?:,SHA-(\d+))?\]", lambda m: f"[curve = {m[1]}_{m[2]}]\n[H = {m[3] or 1}]", open(path).read())
    f = {}
    for key, value in re.findall(r"^\[?(\w+) = (\w+)", text, re.M):
        f[key] = value
        tail = lambda: f"SHA-{f['H']}-{f['curve'].replace('_', '-')} x{f['Msg']}"
        if key == "S" and "k" in f:
            yield f"ECDSA-sign-{tail()} {n(f['d'])} 1 {n(f['k'])} => {n(f['R'])} {n(f['S'])}"
        elif key == "Result":
            yield f"ECDSA-verify-{tail()} {n(f['R'])} {n(f['S'])} {n(f['Qx'])} {n(f['Qy'])} => {int(value == 'P')}"

def wycheproof_ecdsa(path):
    """Cases on the encoding of a signature, which this standard does not give, are left out."""
    for g in groups(path):
        key = g["publicKey"]
        curve = re.sub(r"secp(\d+)r1", r"P-\1", key["curve"])
        for t in g["tests"]:
            sig, size = bytes.fromhex(t["sig"]), (key["keySize"] + 7) // 8
            if g["type"] == "EcdsaVerify":
                if {"BerEncodedSignature", "InvalidEncoding", "InvalidTypesInSignature", "MissingZero"} & set(t["flags"]):
                    continue
                try:
                    r, s = (int.from_bytes(parts(x), "big", signed=True) for x in parts(sig))
                    der = lambda v: bytes([2, l := v.bit_length() // 8 + 1]) + v.to_bytes(l, "big", signed=True)
                    assert sig[0] == 48 and sig.endswith(body := der(r) + der(s)) and len(sig) - len(body) == 2 + (len(body) > 127)
                except Exception:
                    continue
            elif len(sig) != 2 * size:
                continue
            else:
                r, s = int.from_bytes(sig[:size], "big"), int.from_bytes(sig[size:], "big")
            yield (f"ECDSA-verify-{name(g['sha'])}-{curve} x{t['msg']} {r} {s} {n(key['wx'])} {n(key['wy'])} => "
                   f"{int(t['result'] == 'valid')}")

def verify(op, M, S, Q, C, valid):
    """Strings of the wrong length are left out."""
    if len(S) == 2 * len(Q) == (128 if "25519" in op else 228):
        yield from (f"{op}-verify {e} x{M} x{S} x{Q} x{C} => {int(valid)}" for e in (0, 1))

def wycheproof_eddsa(path):
    for g in groups(path):
        for t in g["tests"]:
            yield from verify(g["publicKey"]["curve"].replace("edwards", "Ed"), t["msg"], t["sig"], g["publicKey"]["pk"],
                              "", t["result"] == "valid")

def acvp_eddsa(path):
    file = json.load(open(path))
    for g in file["testGroups"]:
        curve = g["curve"].replace("ED-", "Ed")
        for t in g["tests"]:
            t, op = {**g, **t}, curve + "ph" * g.get("preHash", False)
            if file["mode"] in ("keyGen", "keyVer"):
                yield f"{curve}-keyPair x{t['d']} => x{t['d']} x{t['q']}" if t.get("testPassed", True) else \
                      f"{curve}-decode x{t['q']} => fail"
            elif file["mode"] == "sigGen":
                yield f"{op}-sign x{t['message']} x{t['d']} x{t['q']} x{t['context']} => x{t['signature']}"
            else:
                yield from verify(op, t["message"], t["signature"], t["q"], t.get("context", ""), t["testPassed"])

def sign_input(path):
    for line in open(path):
        k, Q, M, S = line.split(":")[:4]
        yield f"Ed25519-keyPair x{k[:64]} => x{k[:64]} x{Q}"
        yield f"Ed25519-sign x{M} x{k[:64]} x{Q} x => x{S[:128]}"
        yield from verify("Ed25519", M, S[:128], Q, "", True)

def wycheproof_primality(path):
    """Negative numbers and those up to 43, which 40 bases or the sequence of the Lucas test would reach, are left out."""
    for g in groups(path):
        for t in g["tests"]:
            w = int.from_bytes(bytes.fromhex(t["value"]), "big", signed=True)
            if w > 43:
                prime = int(t["result"] == "valid")
                yield f"test 1000 {w >> 1 & 1} 40 1 {w} => 1 {prime}\ntest 0 {w >> 2 & 1} 40 1 {w} => 0 {prime}"

def acvp_sha3(path):
    """A partial last octet has its bits at the top."""
    file = json.load(open(path))
    h = file["algorithm"]
    for t in (t for g in file["testGroups"] if g["testType"] == "AFT" for t in g["tests"]):
        bits = "".join(f"{o:08b}" for o in bytes.fromhex(t["msg"]))[:t["len"]]
        yield f"hash-{h} b{bits} => x{t['md']} {200 - int(h[5:]) // 4} {h[5:]}"

def cctv_candidates(path):
    """Candidates among which two are prime, the last and one that Fermat's test finds."""
    ws = [n(line) for line in open(path)]
    i, last = [i for i, w in enumerate(ws) if pow(2, w - 1, w) == 1]
    assert last == len(ws) - 1
    listed = lambda l: f"{len(l)} {' '.join(map(str, l))}"
    yield f"probablePrimes 4 {2 * ws[0].bit_length()} 65537 0 0 {listed(ws[:i + 1])} {listed(ws[i + 1:])} => {ws[i]} {ws[-1]}"
    for j, w in enumerate(ws):
        yield f"test {1000 * (j & 1)} {j >> 1 & 1} 4 1 {w} => {j & 1} {int(j in (i, last))}"
        if j % 16 == 0 or j in (i, last):
            yield f"Lucas {w} => {int(j in (i, last))}"

def cctv_eddsa(path):
    """The plain equation only where the flags, which are set with the digest reduced, decide it."""
    for Q, M, S, multiplied, plain, _ in Rfc8032.cctv(path):
        for e, valid in enumerate((plain, multiplied)):
            if valid is not None:
                yield f"Ed25519-verify {e} x{M} x{S} x{Q} x => {int(valid)}"

def boringssl_numbers(path):
    """Bases that B.3.1 does not draw, and numbers outside the domains of B.1 and B.5, are left out."""
    orders = {c: n(x) for c, x in ORDERS.items()}
    for r in boringssl(path):
        if "W" in r and 1 < n(r["B"]) < n(r["W"]) - 1:
            yield f"round {n(r['W'])} {n(r['B'])} => " + ("1 1" if r["Result"] == "PossiblyPrime" else "0 0")
        elif "ModInv" in r and 0 < n(r["A"]) < n(r["M"]):
            yield f"inverse {n(r['A'])} {n(r['M'])} => {n(r['ModInv'])}"
        elif "Inverse" in r and 0 < n(r["A"]) < orders[r["Curve"]]:
            yield f"inverse {n(r['A'])} {orders[r['Curve']]} => {n(r['Inverse'])}"
        elif "P" in r and n(r["P"]) > 2:
            yield f"Jacobi {n(r['A'])} {n(r['P'])} => {int(n(r['ModSqrt']) > 0)}" if "A" in r else \
                  f"Jacobi {n(r['NotModSquare'])} {n(r['P'])} => -1"

ORDERS = {"P-224": "f" * 28 + "16a2e0b8f03e13dd29455c5c2a3d",
          "P-256": "ffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551",
          "P-384": "f" * 48 + "c7634d81f4372ddf581a0db248b0a77aecec196accc52973",
          "P-521": "1" + "f" * 65 + "a51868783bf2f966b7fcc0148f709a5d03bb5c9b8899c47aebb6fb71e91386409"}

def boringssl_ecdsa(path):
    """The cases that follow those from CAVP, on the curves of SP 800-186."""
    for r in boringssl(path, "# The following tests"):
        if r["Curve"] in ORDERS:
            rs = f"{n(r['R'])} {n(r['S'])}"
            if "K" in r:
                yield f"digest-sign-{r['Curve']} x{r['Digest']} {n(r['Private'])} 1 {n(r['K'])} => {rs}"
            yield f"digest-verify-{r['Curve']} x{r['Digest']} {rs} {n(r['X'])} {n(r['Y'])} => {int('Invalid' not in r)}"

def botan(path):
    """Primes up to 43, and numbers outside the domain of B.1, are left out. The file for ECDSA gives hash values."""
    if "isprime" in path:
        for part, prime in zip(open(path).read().split("[NonPrime]"), (1, 0)):
            for w in (int(x, 0) for x in re.findall(r"(?m)^X = (\w+)", part)):
                if w > 43:
                    yield f"test 0 {w >> 1 & 1} 40 1 {w} => 0 {prime}"
        return
    for r in boringssl(path):
        v = lambda k: int(r[k], 0)
        if "J" in r:
            yield f"Jacobi {v('A')} {v('N')} => {v('J')}"
        elif "R" in r:
            yield f"perfectSquare {v('X')} {2 ** -(-v('X').bit_length() // 2) - 1} => {int(v('R') > 0)}"
        elif "Modulus" in r and 0 < v("Input") < v("Modulus"):
            yield f"inverse {v('Input')} {v('Modulus')} => {v('Output') or 'fail'}"
        elif r.get("Group") in NAMES:
            half = len(r["Signature"]) // 2
            yield (f"digest-verify-{NAMES[r['Group']]} x{r['Msg']} {n(r['Signature'][:half])} {n(r['Signature'][half:])} "
                   f"{v('Px')} {v('Py')} => {r.get('Valid', 1)}")

FORMATS = {"fips186-botan": lambda path: dict.fromkeys(botan(path)), "fips186-cctv-candidates": cctv_candidates, "fips186-cctv-eddsa": cctv_eddsa,
           "fips186-boringssl-numbers": lambda path: dict.fromkeys(boringssl_numbers(path)),
           "fips186-boringssl-ecdsa": boringssl_ecdsa, "fips186-acvp-sha3": acvp_sha3, "fips186-acvp-rsa-keys": acvp_rsa_keys, "fips186-acvp-ecdsa": acvp_ecdsa, "fips186-cavp-ecdsa": cavp_ecdsa,
           "fips186-wycheproof-ecdsa": wycheproof_ecdsa, "fips186-wycheproof-eddsa": wycheproof_eddsa,
           "fips186-acvp-eddsa": acvp_eddsa, "fips186-sign-input": sign_input,
           "fips186-wycheproof-primality": wycheproof_primality,
           **{f"fips186-{f}": rsa(f) for f in ("rsa-laboratories", "wycheproof-rsa", "acvp-rsa", "cavp-rsa")}}
