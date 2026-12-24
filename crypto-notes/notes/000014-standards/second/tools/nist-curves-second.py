#!/usr/bin/env python3
"""nist-curves-second.py SP800-186.txt SEC1.txt ACVP WYCHEPROOF CRYPTOGRAPHY_VECTORS: writes the files of
vectors/Sp800186Second and vectors/Sec1Second. The texts are extracted from the PDF files, ACVP is
gen-val/json-files and WYCHEPROOF is testvectors_v1. It needs the openssl command with binary curves, whose keys are new
in each run."""
import hashlib, json, os, random, re, subprocess, sys
here = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, here + "/random")
from curves_second import *
sp, sec1, acvp, wyche, cv = sys.argv[1:]
files, rng = {}, random.Random(186)
def out(f, op, args, res):
    files.setdefault(f, []).append(" ".join(f"second.{op} {args} => {res}".split()))
ssl = lambda *a, **k: subprocess.run(["openssl", *a], capture_output=True, check=True, **k).stdout
tests = lambda d: [(g, t) for g in json.load(open(f"{acvp}/{d}/internalProjection.json"))["testGroups"] for t in g["tests"]]
I = lambda s: int(s, 16)
def der(b):
    """The (tag, contents) pairs in b."""
    r = []
    while b:
        n, k = (b[1], 2) if b[1] < 128 else (int.from_bytes(b[2:b[1] - 126], "big"), b[1] - 126)
        r.append((b[0], b[k:k + n])); b = b[k + n:]
    return r
num = lambda s: int.from_bytes(s, "big")

def curve(name):
    raw = ssl("ecparam", "-name", name, "-param_enc", "explicit", "-outform", "DER")
    _, fid, c, G, n, h = [x[1] for x in der(der(raw)[0][1])]
    (_, a), (_, b), *seed = der(c); l = len(G) // 2; par = der(fid)[1]
    if par[0] == 2:
        E = Prime(num(par[1]), num(a), num(b)); E.K = f"0 {E.q}"
    else:
        (_, m), _, (t, k) = der(par[1])
        F = Poly(1 << num(m) | 1 | sum(1 << num(x) for _, x in (der(k) if t == 0x30 else [(t, k)])))
        E = Binary(F, num(a), num(b)); E.K = F.args
    E.G, E.n, E.h, E.raw, E.l, E.name = (num(G[1:l + 1]), num(G[l + 1:])), num(n), num(h), raw, l, name
    E.seed = seed[0][1][1:] if seed else None
    E.curve = f"{E.K} {E.a} {E.b}"; E.T = f"{E.curve} {show(E.G)} {E.n} {E.h}"
    return E
NAMES = {"P-192": "prime192v1", "P-224": "secp224r1", "P-256": "prime256v1", "P-384": "secp384r1", "P-521": "secp521r1",
         "secp256k1": "secp256k1", "B-163": "sect163r2", "sect163r1": "sect163r1", "sect239k1": "sect239k1"}
NAMES |= {f"K-{m}": f"sect{m}k1" for m in (163, 233, 283, 409, 571)} | {f"B-{m}": f"sect{m}r1" for m in (233, 283, 409, 571)}
C = {k: curve(v) for k, v in NAMES.items()}
size = lambda c: int(c[-3:])

# SP 800-186: the values printed in hexadecimal, the examples, and OpenSSL's parameters.
A = "Sp800186Second/"
text = re.sub(r"\n[^\n]*NIST SP 800-186[^\n]*|\nFebruary 2023[^\n]*|\n[^\n]*Domain Parameters *(?=\n)|\n\d\d *(?=\n)", "", open(sp).read())
def printed(section, name):
    s = text[text.index("\n" + section + ".", 20000):]
    s = re.search(rf"\n\s*{name}:\s*(.*?)\n\s*(?:\w+:|The |Curve)", s, re.S)[1]
    if m := re.search(r"(2(\d{3}) ([+−]) +|− )?0x([0-9a-f\s]+)", s):
        v = I(re.sub(r"\s", "", m[4]))
        return 2 ** int(m[2]) + (v if m[3] == "+" else -v) if m[2] else -v if m[1] else v
    return int(s.replace("−", "-"))
D = {}
for i, (name, k) in enumerate([("W-25519", "ab"), ("W-448", "ab"), ("Curve25519", "AB"), ("Curve448", "AB"), ("Edwards25519", "ad"),
                               ("Edwards448", "ad"), ("E448", "ad")]):
    sec = ["3.2.1.6", "3.2.1.7", "3.2.2.1", "3.2.2.2", "3.2.3.1", "3.2.3.2", "3.2.3.3"][i]
    p, h, n, t, a, b, x, y = [printed(sec, f) for f in ("p", "h", "n", "tr", *k, *(("Gu", "Gv") if k == "AB" else ("Gx", "Gy")))]
    D[name] = p, a % p, b, (x, y), n
    out(A + "text", name, "", f"{p} {h} {n} {t} {a % p} {b} {x} {y} {t} {p + 1 + t}")
    out(A + "text", name + "-full", f"{x} {y}", f"{x} {y}")
    out(A + "text", "criteria", f"{p} {h * n} {h} {n} {n}", "b1")
for i, c in enumerate(("P-224", "P-256", "P-384", "P-521")):
    p, b, s, v = [printed(f"3.2.1.{i + 2}", f) for f in ("p", "b", "Seed", "c")]
    out(A + "text", "verifyPrime", f"{p} {b} 160 x{s:040x}", f"{v} b1")
out(A + "text", "sequence", "7 4 12", F := "0 1 5 2 1 6 5 3 3 2 4 0 4 6 6 4 0 4 2 3 3 5 6 1 2 5 1 0")
out(A + "text", "sequence", "7 4 17", F)
for u, v, c in ((0b1010111, 0b1100001, 1), (0b0101111, 0b1000011, 0), (0b1101011, 0b1110000, 1)):
    out(A + "text", "formula", f"7 4 12 {u} {v}", f"b{c}")
out(A + "text", "normal-mul", f"7 4 12 {0b1010111} {0b1100001}", f"{0b1011001} {0b1101011}")
text = text.replace("60995838145", "6099538145")  # s1(571) is printed with a digit too many
for m, s in re.findall(r"Curve K-(\d+):\s+(s0.*?)(?=Curve K-|The following)", text, re.S):
    out(A + "text", "koblitz-sequences", f"{m} {int(m == '163')}",
        " ".join(re.sub(r"[\\\s]", "", v).replace("–", "-") for v in re.findall(r"=\s*(–?[\d\\\s]+)", s)))
for c, T in zip(("233", "283", "409", "571"), (2, 6, 4, 10)):
    if c < "3": out(A + "text", "fieldPolynomial", c, C["K-" + c].F.f)
    for c in ("K-" + c, "B-" + c):
        E = C[c]; t = E.q + 1 - E.h * E.n
        out(A + "openssl", c, "", f"{size(c)} {E.F.f} {T} {E.h} {E.n} {t} {E.a} {E.b} {show(E.G)} {t}")
        out(A + "openssl", c + "-normal", "", f"{E.a} {E.b} {show(E.G)} b1")
        if size(c) < 300: out(A + "text", c + "-polynomial", "", "b1")
        out(A + "text", c + "-seed", "", "b1" if c[0] == "B" else "fail")
        out(A + "text", "criteria", f"{E.q} {E.h * E.n} {E.h} {E.n} {E.n}", "b1")
for m, f in ((2, 7), (7, 0x83), (8, 0x11b), (13, 0x201b), (16, 0x1002b), (163, C["K-163"].F.f), (1, "fail")):
    out(A + "text", "fieldPolynomial", m, f)
# The maps of Appendix B on multiples of the base points, each computed on its own curve.
class Ed(Group):
    def __init__(E, p, a, d): E.p, E.a, E.d = p, a, d
    def add(E, P, Q):
        if not (P and Q): return P or Q
        (x, y), (u, v), p = P, Q, E.p; t = E.d * x * y * u * v
        return (x * v + y * u) * pow(1 + t, -1, p) % p, (y * v - E.a * x * u) * pow(1 - t, -1, p) % p
mul = lambda c, k: (Prime if c[0] == "W" else Ed)(*D[c][:3]).mul(k % D[c][4], D[c][3])
def mont(c, k):
    (x, y), (p, a) = mul("W-" + c, k), D["Curve" + c][:2]
    return (x - a * pow(3, -1, p)) % p, y
for k in (1, 2, rng.randrange(2 ** 250), rng.randrange(2 ** 250)):
    for a, P, b, Q in (("Curve25519", mont("25519", k), "Edwards25519", mul("Edwards25519", -k)), ("Curve448", mont("448", k), "E448", mul("E448", k))):
        out(A + "maps", f"{a}-{b}", show(P), show(Q)); out(A + "maps", f"{b}-{a}", show(Q), show(P))
        out(A + "maps", f"{a}-W{a[5:]}", show(P), show(mul("W-" + a[5:], k)))
        out(A + "maps", a + "-full", show(P), show(P))
    out(A + "maps", "Edwards448-Curve448", show(mul("Edwards448", k)), show(mont("448", k)))
    out(A + "maps", "Curve448-Edwards448", show(mont("448", k)), show(mul("Edwards448", 4 * k)))
    out(A + "maps", "Edwards448-E448", show(mul("Edwards448", k)), show(mul("E448", k)))
for a, b in (("Curve25519", "Edwards25519"), ("Curve448", "E448")):
    for P, Q in (("fail", "0 1"), ("0 0", f"0 {D[a][0] - 1}")):
        out(A + "maps", f"{a}-{b}", P, Q); out(A + "maps", f"{b}-{a}", Q, P)
    out(A + "maps", f"{a}-W{a[5:]}", "fail", "fail"); out(A + "maps", a + "-full", "0 0", "b0"); out(A + "maps", b + "-full", "0 1", "b0")
for y in (1, D["E448"][0] - 1):
    out(A + "maps", "Edwards448-E448", f"0 {y}", "0 1")
for g, t in tests("EDDSA-KeyVer-1.0"):
    c = "Edwards" + g["curve"][3:]; p, a, d = D[c][:3]; q = num(bytes.fromhex(t["q"])[::-1]); top = 4 * len(t["q"]) - 1
    y = q % 2 ** top; u, v = (y * y - 1) % p, (d * y * y - a) % p
    xs = [x for x in sqrt(u * pow(v, -1, p), p) if x & 1 == q >> top]
    out(A + "acvp", c + "-full", f"{xs[0] if xs else 1} {y}", f"{xs[0]} {y}" if t["testPassed"] else "b0")
seen = set()
for g, t in tests("ECDSA-KeyGen-1.0") + tests("ECDSA-KeyGen-FIPS186-5"):
    c, d, Q = g["curve"], I(t["d"]), f"{I(t['qx'])} {I(t['qy'])}"
    if c[0] == "K" and (size(c) < 300 or c not in seen):
        out(A + "acvp-long", "koblitz", f"{C[c].K} {show(C[c].G)} 0 {rng.randrange(6, 20)} {d}", Q)
    if c[0] != "P" and c not in seen:
        out(A + "acvp-long", c + "-mul", d, Q); seen.add(c)
for g, t in tests("ECDSA-KeyVer-1.0") + tests("ECDSA-KeyVer-FIPS186-5"):
    c, Q = g["curve"], f"{I(t['qx'])} {I(t['qy'])}"
    if c[0] != "P" and size(c) > 200:
        out(A + "acvp", c + "-partial", Q, Q if t["testPassed"] else "b0")
        if size(c) < 300 or not t["testPassed"]:
            out(A + "acvp-long", c + "-full", Q, Q if t["testPassed"] else "b0")
    if c[0] == "P" or size(c) < 200:
        out("Sec1Second/acvp", "validation", f"{C[c].T} {Q}", Q if t["testPassed"] else "b0")
for g, t in tests("KAS-ECC-CDH-Component-1.0")[25:29]:
    out(A + "acvp", "koblitz", f"{C['K-163'].K} {show(C['K-163'].G)} 1 16 {I(t['privateIut'])}", f"{I(t['publicIutX'])} {I(t['publicIutY'])}")

# SEC 1.
B = "Sec1Second/"
HASH = {"SHA-1": 160, "SHA2-224": 224, "SHA2-256": 256, "SHA2-384": 384, "SHA2-512": 512}
slow = lambda c: B + ("acvp" if c[0] == "P" and size(c) < 300 else "acvp-long")
for i, (g, t) in enumerate(tests("kdf-components-ansix9.63-1.0")):
    if g["hashAlg"] in HASH and i % 16 == 0:
        out(B + "acvp", "X963KDF", f"{HASH[g['hashAlg']]} x{t['z']} {g['keyDataLength'] // 8} x{t['sharedInfo']}".lower(), "x" + t["keyData"].lower())
for sec in open(cv + "/KDF/ansx963_2001.txt").read().split("[SHA-")[1:]:
    for z, s, k in re.findall(r"Z = (\w+)\nSharedInfo = (\w*)\n.*?key_data = (\w+)", sec, re.S)[:3]:
        out(B + "cavp", "X963KDF", f"{160 if sec[:2] == '1]' else sec[:3]} x{z} {len(k) // 2} x{s}", "x" + k)
for c, M, x, y in re.findall(r"CURVE = (\w+)\nPOINT = (\w+)\nX = (\w+)\nY = (\w+)", open(cv + "/asymmetric/EC/compressed_points.txt").read()):
    out(B + "cavp", "octetsToPoint", f"{C['P-256' if 'R' in c else 'secp256k1'].curve} x{M}", f"{I(x)} {I(y)}")
seen = {}
def few(key, n):
    seen[key] = seen.get(key, 0) + 1
    return seen[key] <= n
for g, t in tests("ECDSA-SigVer-1.0"):
    c = g["curve"]
    if g["hashAlg"] in HASH and "conformance" not in g and \
            (few((c, g["hashAlg"]), 1) if c[0] == "P" else few((c, t["reason"]), 1) if size(c) < 200 else t["testPassed"] and few(c, 1)):
        a = f"x{t['message'].lower()} {I(t['r'])} {I(t['s'])}"
        out(slow(c), "verify", f"{C[c].T} {HASH[g['hashAlg']]} {I(t['qx'])} {I(t['qy'])} {a}", bit(t["testPassed"]))
        if t["testPassed"] and size(c) < 240:
            out(slow(c), "alternativeVerify", f"{C[c].T} {HASH[g['hashAlg']]} {I(t['d'])} {a}", "b1")
            out(slow(c), "recover", f"{C[c].T} {HASH[g['hashAlg']]} {I(t['qx'])} {a}", f"{I(t['qx'])} {I(t['qy'])}")
for g, t in tests("ECDSA-SigGen-1.0"):
    c = g["curve"]
    if g["hashAlg"] in HASH and "conformance" not in g and not g["componentTest"] and size(c) < 260 and few(("sign", c, g["hashAlg"]), 1):
        out(slow(c), "sign", f"{C[c].T} {HASH[g['hashAlg']]} {I(g['d'])} x{t['message'].lower()} 1 {I(t['k'])}", f"{I(t['r'])} {I(t['s'])}")
for g, t in tests("KAS-ECC-CDH-Component-1.0"):
    if few(("cdh", c := g["curve"]), 5):
        out(slow(c), "diffieHellman", f"{C[c].T} b1 {I(t['privateIut'])} {I(t['publicServerX'])} {I(t['publicServerY'])}", I(t["z"]))
for g, t in tests("KAS-ECC-1.0") + tests("KAS-ECC-SSC-Sp800-56Ar3"):
    c, s = g.get("curve") or g["domainParameterGenerationMode"], g["scheme"]
    if t["testPassed"] and "z" in t and few((s, c, g["kasRole"]), 1 if size(c) > 300 else 3):
        pub = lambda who: " ".join(str(I(t.get(f"ephemeralPublic{who}{k}") or t[f"staticPublic{who}{k}"])) for k in "XY")
        if "Mqv" in s:
            out(slow(c), "MQV", f"{C[c].T} {I(t['staticPrivateIut'])} {I(t.get('ephemeralPrivateIut') or t['staticPrivateIut'])} {pub('Iut')} "
                f"{I(t['staticPublicServerX'])} {I(t['staticPublicServerY'])} {pub('Server')}", I(t["z"]))
        elif s == "staticUnified":
            out(slow(c), "diffieHellman", f"{C[c].T} b1 {I(t['staticPrivateIut'])} {pub('Server')}", I(t["z"]))
for f, c in (("secp256r1_ecpoint", "P-256"), ("secp224r1_ecpoint", "P-224"), ("sect283k1", "K-283"), ("sect283r1", "B-283")):
    for t in json.load(open(f"{wyche}/ecdh_{f}_test.json"))["testGroups"][0]["tests"]:
        Q = bytes.fromhex(t["public"])
        if c[0] != "P":
            if "InvalidAsn" in t["flags"] or bytes.fromhex("06052b81040010" if c[0] == "K" else "06052b81040011") not in Q:
                continue
            Q = der(der(Q)[0][1])[1][1][1:]
        if few((c, *t["flags"]), 2 if c[0] != "P" else 3):
            ok = t["result"] == "valid" or t["result"] == "acceptable" and "Compressed" in "".join(t["flags"])
            out(B + ("wycheproof" if c[0] == "P" else "wycheproof-long"), "diffieHellman-octets", f"{C[c].T} {I(t['private'])} {hexs(Q)}",
                "x" + t["shared"] if ok else "b0")
for c, E in C.items():
    m, prime = (E.q - 1).bit_length(), isinstance(E, Prime)
    t = {192: 80, 163: 80, 224: 112, 233: 112, 239: 112, 256: 128, 283: 128, 384: 192, 409: 192}.get(m, 256)
    f = B + ("openssl" if prime or m < 200 else "openssl-long")
    v = [E.q, E.a, E.b, *E.G, E.n, E.h] if prime else [m, E.F.f, E.a, E.b, *E.G, E.n, E.h]
    op = "validatePrime" if prime else "validateBinary"
    out(f, op, f"{t} " + " ".join(map(str, v)), "b1")
    if m < 200 and c != "sect163r1":
        w = lambda i, x, t=t: out(f, op, f"{t} " + " ".join(map(str, v[:i] + [x] + v[i + 1:])), "b0")
        w(0, v[0], 112)
        for i in range(len(v)):
            w(i, v[i] + 2); w(i, 0)
            if len(v) - 7 < i - (not prime) < len(v) - 2 - (not prime):
                w(i, v[i] + E.q)
        g = f"{E.T} {t} {E.h * E.n} {E.n - 1} {E.n + 1}"
        out(f, "generated", f"{g} {E.n - 1} {E.n + 1}", "b1")
        for bad in (f"{g} {E.n - 1}", f"{g} {E.n + 1}", f"{E.T} 112 {E.h * E.n} {E.n - 1} {E.n + 1} {E.n - 1} {E.n + 1}",
                    f"{E.T} {t} {E.h * E.n + 1} {E.n - 1} {E.n + 1} {E.n - 1} {E.n + 1}"):
            out(f, "generated", bad, "b0")
    out(B + "openssl", "SpecifiedECDomain", f"{E.T} 1 b0 {hexs(E.seed) if E.seed else 'fail'} b1 b0", hexs(E.raw))
    if E.seed and prime:
        out(B + "openssl", "curveSelection", f"{E.K} 160 {hexs(E.seed)} {E.a}", min(E.b, E.q - E.b))
    key = ssl("ecparam", "-name", E.name, "-genkey", "-noout", "-outform", "DER")
    _, (_, d), (_, oid), (_, Q) = der(der(key)[0][1]); Q = der(Q)[0][1][1:]; x, y = num(Q[1:E.l + 1]), num(Q[E.l + 1:])
    if len(oid) == 7:
        out(B + "openssl", "ECPrivateKey", f"{E.T} {num(d)} {oid[-1]} {x} {y}", hexs(key))
        for form in ("uncompressed", "compressed"):
            spki = ssl("ec", "-inform", "DER", "-pubout", "-outform", "DER", "-conv_form", form, input=key)
            out(B + "openssl", "SubjectPublicKeyInfo", f"{E.K} {oid[-1]} {bit(form[0] == 'c')} {x} {y}", hexs(spki))
            out(B + "openssl", "octetsToPoint", f"{E.curve} {hexs(der(der(spki)[0][1])[1][1][1:])}", f"{x} {y}")
for c, sec in (("B-233", 2), ("B-283", 3), ("B-409", 4), ("B-571", 5)):
    s = text[text.index(f"\n3.3.2.{sec}.", 20000):]; s = s[s.index("Normal basis"):]
    out(B + "text", "curveSelection", f"{C[c].K} 160 {hexs(C[c].seed)} 1", I(re.sub(r"\s", "", re.search(r"b:\s*0x([0-9a-f\s]+)", s)[1])))
E = C["P-192"]
for v, seed, h, res in ((2, "x00", 1, 1), (3, "x00", 0, 1), (2, "fail", 0, 0), (4, "x00", 0, 0), (0, "fail", 0, 0)):
    (_, fid), (_, c), (_, G), (_, n) = der(der(E.raw)[0][1])[1:5]
    t = lambda tag, c: bytes([tag]) + (b"\x81" if len(c) > 127 else b"") + bytes([len(c)]) + c
    body = t(2, bytes([v])) + t(0x30, fid) + t(0x30, c[:52] + b"\3\2\0\0") + t(4, bytes([2 + E.G[1] % 2]) + G[1:25]) + t(2, n)
    out(B + "text", "SpecifiedECDomain", f"{E.T} {v} b1 {seed} b0 b{h}",
        hexs(t(0x30, body + bytes.fromhex("300706052b0e03021a") * h)) if res else "fail")
for K in ("5 1", "5 7", "5 4", "5 30"):
    out(B + "text", "FieldID", K, "fail")
poly = lambda *k: sum(1 << i for i in k) + 1
out(B + "text", "sizes", "", f"192 224 256 384 521 163 {poly(163, 7, 6, 3)} 233 {poly(233, 74)} 239 {poly(239, 36)} {poly(239, 158)} "
    f"283 {poly(283, 12, 7, 5)} 409 {poly(409, 87)} 571 {poly(571, 10, 5, 2)}")
for t, p, ms in ((80, 192, [163]), (112, 224, [233, 239]), (128, 256, [283]), (192, 384, [409]), (256, 521, [571])):
    for m in (163, 233, 239, 283, 409, 571, 2 * t + 1):
        out(B + "text", "levels", f"{t} {m}", f"{p} {bit(m in ms)}")
out(B + "text", "levels", "96 233", "fail")
for h in (160, 224, 256, 384, 512):
    out(B + "text", "hashmaxlen", h, f"{h // 8} {2 ** (61 if h < 300 else 125) - 1}")
out(B + "text", "X963KDF", f"160 x00 {20 * (2 ** 32 - 1)} x", "b0")
# The object identifiers as the module of C.8 gives them, encoded by OpenSSL.
s = " ".join(l for l in open(sec1).read().split("\n") if "Page " not in l and "SEC 1 Ver" not in l)
oid = {n: re.sub(r"[\w-]+\((\d+)\)", r"\1", b).split() for n, b in re.findall(r"([a-zA-Z][\w-]*) OBJECT IDENTIFIER ::= \{([^}]*)\}", s)}
full = lambda n: oid[n] if oid[n][0].isdigit() else full(oid[n][0]) + oid[n][1:]
names = re.search(r"identifiers.*?\[(.*?)\]", open(here + "/../lean/Run/Sec1Second.lean").read(), re.S)[1]
for i, n in enumerate(names.replace(",", " ").split()):
    out(B + "text", "identifier", i, hexs(ssl("asn1parse", "-genstr", "OID:" + ".".join(full(n.replace("_", "-"))), "-noout", "-out", "/dev/stdout")))

for f, lines in files.items():
    if f.endswith("long"):  # what takes minutes for each line is left out
        lines = [l for l in lines if not re.match(r"\S*(409|571)-(mul|poly)|\S+ (192 409|256 571|409|571) ", l)]
        lines = [l for i, l in enumerate(lines) if i % 3 == 0 or not re.match(r"\S*283-full|\S+ 283 ", l)]
    os.makedirs(os.path.dirname(f"{here}/../vectors/{f}"), exist_ok=True)
    open(f"{here}/../vectors/{f}.vec", "w").write("\n".join(lines) + "\n")
