#!/usr/bin/env python3
"""rfc6979-second.py text rfc6979.txt: the vectors of A.2, with the parameters of each curve from OpenSSL. In
../vectors/Rfc6979Second, rfc-alternate.vec has every other line "alternate", from the first. Of the other lines,
rfc-short.vec has every tenth from the third, and rfc-long.vec has the rest.
rfc6979-second.py acvp FILE 1 | awk 'NR % 44 == 34' > acvp.vec: tests of ACVP's DetECDSA, where 1 is the step."""
import functools, hashlib, json, re, subprocess, sys

NAMES = {"P-192": "prime192v1", "P-224": "secp224r1", "P-256": "prime256v1", "P-384": "secp384r1", "P-521": "secp521r1",
         "B-163": "sect163r2", **{f"K-{m}": f"sect{m}k1" for m in (163, 233, 283, 409, 571)},
         **{f"B-{m}": f"sect{m}r1" for m in (233, 283, 409, 571)}}

@functools.cache
def curve(name):
    out = subprocess.check_output(f"openssl ecparam -name {NAMES[name]} -param_enc explicit -text -noout".split(), text=True)
    def field(key):
        m = re.search(rf"^{key}(?: \(.*\))?:[ \t]*(\d+)?.*\n((?:\s+[0-9a-f:]+\n)*)", out, re.M)
        return hex(int(m[1]))[2:] if m[1] else re.sub(r"[\s:]", "", m[2])
    G = field("Generator")[2:]
    f, a, b, q = (int(field(k), 16) for k in ("Prime" if name[0] == "P" else "Polynomial", "A", "B", "Order"))
    x, y = int(G[:len(G) // 2], 16), int(G[len(G) // 2:], 16)
    return ("prime", f"{f} {a} {b} {x} {y} {q}") if name[0] == "P" else ("binary", f"{f} {a} {x} {y} {q}")

def text(path):
    body = re.sub(r"\n\s*Pornin .*?\n|\n\s*RFC 6979 .*?\n", "\n", open(path).read())
    for part in re.split(r"\nA\.2\.\d+\. ", body)[1:]:
        head, *signatures = part.split("With ")
        value = lambda key, s: int("".join(re.search(rf"\b{key} = ((?:[0-9A-F]+\s+)+)", s + " ")[1].split()), 16)
        for s in signatures[:10]:
            h, m = re.match(r'(\S+), message = "(\w+)"', s).groups()
            x, k, r, s = value("x", head), value("k", s), value("r", s), value("s", s.split("A.3")[0])
            digest = hashlib.new(h.replace('-', ''), m.encode()).hexdigest()
            if m == "test":
                print(f"alternate {'1 224 256 384 512'.split().index(h[4:])} {value('q', head)} {r} {x} x{digest} => {k}")
            if c := re.search(r"curve: NIST (\S+)", head):
                kind, parameters = curve(c[1])
                assert parameters.endswith(str(value("q", head)))
                print(f"{kind}-{h} {parameters} {x} x{m.encode().hex()} => {value('Ux', head)} {value('Uy', head)} {k} {r} {s}")
            else:
                key = " ".join(str(value(n, head)) for n in "pqgx")
                print(f"DSA-{h} {key} x{m.encode().hex()} => {value('y', head)} {k} {r} {s}")

def acvp(path, step):
    tests = [(g, t) for g in json.load(open(path))["testGroups"] if not g["componentTest"] for t in g["tests"]]
    for g, t in tests[::int(step)]:
        kind, parameters = curve(g["curve"])
        n = lambda s: int(s, 16)
        if "SHAKE" not in g["hashAlg"] and "randomValue" not in t:
            print(f"{kind}-{g['hashAlg'].replace('SHA2', 'SHA')} {parameters} {n(g['d'])} x{t['message']} =>",
                  n(g["qx"]), n(g["qy"]), n(t["k"]), n(t["r"]), n(t["s"]))

{"text": text, "acvp": acvp}[sys.argv[1]](*sys.argv[2:])
