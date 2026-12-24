"""Formats for SP 800-108 and SP 800-56C. The cases with Triple DES are left out."""
import json, os, re
from common import rsp

# The fields are 0 value, 1 counter, 2 Label, 3 separator, 4 Context, 5 [L]2.
ORDER = {"before fixed data": "x000104", "none": "x000104", "after fixed data": "x000401",
         "before iterator": "x010004", "middle fixed data": "x00020104"}
MODE = {"counter": "counter", "feedback": "feedback", "double pipeline iteration": "pipeline"}
name = lambda s: s.replace("SHA2", "SHA").replace("KMAC-", "KMAC")

def cases(path):
    return ((g, t) for g in json.load(open(path))["testGroups"] for t in g["tests"])

def fields(location, fixed, cut=0):
    """The order, Label, Context and [L]2. Data with a zero octet are read in the printed order where they can be."""
    data = bytes.fromhex(fixed)
    if location == "middle fixed data":
        bits = "".join(f"{b:08b}" for b in data)
        return f"{ORDER[location]} b{bits[:cut]} b{bits[cut:]} x"
    if ORDER[location] == "x000104" and 0 in data:
        label, rest = data.split(b"\0", 1)
        return f"0 x{label.hex()} x{rest[:-2].hex()} x{rest[-2:].hex()}"
    return f"{ORDER[location]} x x{fixed} x"

def acvp_kdf(path):
    for g, t in cases(path):
        if "TDES" not in g["macMode"]:
            order, data = fields(g["counterLocation"], t["fixedData"], t["breakLocation"]).split(" ", 1)
            yield (f"{MODE[g['kdfMode']]}-{name(g['macMode'])} {g['counterLength']} {order} x{t['keyIn']} {data} "
                   f"{g['keyOutLength']} x{t['iv']} => x{t['keyOut']}")

def acvp_kmac(path):
    for g, t in cases(path):
        yield (f"KDF-{name(g['macMode'])} x{t['keyDerivationKey']} x{t['context']} {t['derivedKeyLength']} "
               f"x{t['label']} => x{t['derivedKey']}")

def cavp(path):
    v = {}
    for line in open(path):
        if m := re.fullmatch(r"\[?(\w+) ?= ?(\w*)\]?", line.strip()):
            v[m[1]] = m[2]
            if m[1] == "KO" and "TDES" not in v["PRF"]:
                location = v["CTRLOCATION"].lower().replace("_", " ") + " data"
                fixed = v["DataBeforeCtrData"] + v["DataAfterCtrData"] if "middle" in location else v["FixedInputData"]
                order, data = fields(location, fixed, 8 * int(v.get("DataBeforeCtrLen", 0))).split(" ", 1)
                prf = v["PRF"].replace("_", "-").replace("SHA", "SHA-")
                yield f"counter-{prf} {v['RLEN'][:-5]} {order} x{v['KI']} {data} {v['L']} x => x{v['KO']}"

def botan(path):
    """The printed order. In feedback mode a salt that is long enough begins with the IV."""
    for text in re.split(r"^\[SP800-108-", open(path).read(), flags=re.M)[1:]:
        mode, mac, f, r, l = re.match(r"(\w+)\((\w+)\(([\w-]+)\)(?:,(\d+),(\d+))?", text).groups("32")
        for record in text.split("\n\n") if f != "TripleDES" else []:
            if v := dict(re.findall(r"^(\w+) = *(\w*)", record, re.M)):
                h = 0 if mode != "Feedback" else 32 if mac == "CMAC" else 40 if f == "SHA-1" else int(f[4:]) // 4
                L, salt = 4 * len(v["Output"]), v.get("Salt", "")
                h *= len(salt) >= h
                yield (f"{mode.lower()}-{mac}-{f.replace('AES-', 'AES')} {r} 0 x{v['Secret']} x{v.get('Label', '')} "
                       f"x{salt[h:]} x{L:0{int(l) // 4}x} {L} x{salt[:h]} => x{v['Output']}")

def openssl_kmac(path):
    from Sp800135 import evp
    for r in evp(path):
        if "Result" not in r:
            yield f"KDF-{r['mac'].upper()} x{r['key']} x{r['info']} {4 * len(r['Output'])} x{r['salt']} => x{r['Output']}"

def cavp_iterated(path):
    """Feedback and double-pipeline mode."""
    mode = "feedback" if "Feedback" in path else "pipeline"
    for v in rsp(path):
        if "KO" in v and "TDES" not in v["PRF"]:
            location = {"BEFORE_ITER": "before iterator", "AFTER_ITER": "before fixed data", "AFTER_FIXED": "after fixed data",
                        None: "none"}[v.get("CTRLOCATION")]
            order, data = fields(location, v["FixedInputData"]).split(" ", 1)
            prf = v["PRF"].replace("_", "-").replace("SHA", "SHA-")
            yield f"{mode}-{prf} {v.get('RLEN', '0_BITS')[:-5]} {order} x{v['KI']} {data} {v['L']} x{v.get('IV', '')} => x{v['KO']}"

def line(op, args, results, t):
    out = " ".join("x" + r for r in results)
    return f"{op} {args} => {out}" if t.get("testPassed", True) else f"{op}-verify {len(results)} {out} {args} => b0"

def info(p, t):
    party = lambda x: x["partyId"] + x.get("ephemeralData", "")
    parts = {"t": p.get("t"), "uPartyInfo": party(t["fixedInfoPartyU"]), "vPartyInfo": party(t["fixedInfoPartyV"]),
             "l": f"{p['l']:08x}"}
    return "".join(parts[k] for k in p["fixedInfoPattern"].split("||"))

def acvp_one_step(path):
    """The variant without a counter, which SP 800-56C does not define, tests H."""
    for g, t in cases(path):
        p, f = t["kdfParameter"], name(t["kdfParameter"]["auxFunction"])
        salt = "0" if g["kdfConfiguration"].get("saltMethod") == "default" else f"x{p.get('salt')}"
        rest = f"{p['l']} 1000000" + f" {p['l']}" * ("KMAC" in f) + f" {salt}" * ("MAC" in f)
        yield line(f"OneStep-{f}", f"x{p['z']} x{info(p, t)} {rest}", [t["dkm"]], t) if p["kdfType"] == "oneStep" else \
              line(f"H-{f}", f"x{p['z']}{info(p, t)} {rest}", [t["dkm"]], t)

def acvp_two_step(path):
    """HKDF is feedback mode with an empty IV and a counter of 8 bits after the fixed data."""
    for g, t in cases(path):
        many = "dkms" in t
        p, c = (t["kdfMultiExpansionParameter"], g["kdfMultiExpansionConfiguration"]) if many else \
               (t["kdfParameter"], g["kdfConfiguration"])
        mac, salt = p.get("macMode") or "HMAC-" + p["hmacAlg"], "0" if c["saltMethod"] == "default" else "x" + p["salt"]
        head = f"{p.get('counterLen', 8)} {ORDER[p.get('counterLocation', 'after fixed data')]} {salt} x{p['z']} x{p.get('t', '')}"
        steps = p["iterationParameters"] if many else [{"l": p["l"], "fixedInfo": info(p, t)}]
        args = head + "".join(f" x x{s['fixedInfo']} x {s['l']} x{p.get('iv', '')}" for s in steps)
        yield line(f"{'Multiple' if many else 'TwoStep'}-{MODE[p.get('kdfMode', 'feedback')]}-{name(mac)}", args,
                   t["dkms"] if many else [t["dkm"]], t)

def wycheproof_hkdf(path):
    """The valid cases. The empty salt is the default."""
    sha = re.search(r"sha(\d+)", os.path.basename(path))[1]
    for _, t in cases(path):
        if t["result"] == "valid":
            yield (f"TwoStep-feedback-HMAC-SHA-{sha} 8 x000401 {'x' + t['salt'] if t['salt'] else 0} x{t['ikm']} x "
                   f"x x{t['info']} x {8 * t['size']} x => x{t['okm']}")

def acvp_bits(path):
    """The shorter messages for SHA-3 and KMAC, as strings with the most significant bit first. Keys are whole bytes."""
    string = lambda x, n: "b" + "".join(f"{b:08b}" for b in bytes.fromhex(x))[:n]
    f = name(json.load(open(path))["algorithm"])
    for g, t in cases(path):
        if g["testType"] == "AFT" and t.get("len", t.get("msgLen")) < (1200 if "SHA" in f else 20000):
            if "SHA" in f:
                yield f"H-{f} {string(t['msg'], t['len'])} {f[5:]} {t['len']} => x{t['md']}"
            elif not g["xof"] and t["keyLen"] % 8 == 0:
                yield (f"regrouped-{f} x{t['key']} {string(t['msg'], t['msgLen'])} {t['macLen']} "
                       f"x{t.get('customizationHex') or t['customization'].encode().hex()} => x{t['mac']}")

FORMATS = {"acvp-bits": acvp_bits, "acvp-kdf": acvp_kdf, "acvp-kdf-kmac": acvp_kmac, "cavp-kbkdf": cavp,
           "cavp-kbkdf-iterated": cavp_iterated, "botan-kbkdf": botan, "openssl-kdf-kmac": openssl_kmac,
           "acvp-one-step": acvp_one_step, "acvp-two-step": acvp_two_step, "wycheproof-hkdf-two-step": wycheproof_hkdf}
