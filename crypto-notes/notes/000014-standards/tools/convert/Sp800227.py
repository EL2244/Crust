import hashlib, json, re
from Fips203 import acvp_mlkem, every, first
from Sp80056a import HASHES, H, cases

def acvp_kem(path):
    """The three algorithms of ML-KEM, with the parameter set as a number, and their refusal of keys."""
    for kind, line in acvp_mlkem(path):
        p, op, a, b, rest = (line.replace("ML-KEM-", "").replace(".", " ", 1) + " ").split(" ", 4)
        if op.endswith("_internal"):
            yield kind, f"{op[:-9]} {p} {a + b[1:] if op[0] == 'K' else a + ' ' + b} {rest[:-1]}"
        elif rest == "fail ":
            size = 32 if op[0] == "E" else {"512": 768, "768": 1088, "1024": 1568}[p]
            yield kind, f"{op[:2]}caps {p} {a} x{'01' * size} => fail"

def acvp_kc(path):
    """The tags on the given MacData. HMAC with SHA-224 is not in Table 1, and SP 800-56A customizes KMAC with "KC"."""
    for g in json.load(open(path))["testGroups"]:
        name, t = g["keyAgreementMacType"].replace("-", ""), g["macLen"]
        for case in g["tests"] if "HMAC" not in name else []:
            yield g["tgId"], f"MacTag-{name} x{case['macKey']} x{case['macData']} {t} x4b43 {t} => x{case['tag']}"

def acvp_ecdh(path):
    """C(1e, 1s, ECC CDH) on P-224. A private key d is given as the candidate d - 1, and a damaged public key is sent."""
    for g, t in cases(path):
        if g["scheme"] == "onePassDh" and "oi" in t:
            U, V = ("Iut", "Server") if g["kasRole"] == "initiator" else ("Server", "Iut")
            point = lambda key: f"{int(t[key + 'X'], 16)} {int(t[key + 'Y'], 16)}"
            ek, c, why = point("staticPublic" + V), point("ephemeralPublic" + U), t["testCaseDisposition"]
            d, e = int(t["staticPrivate" + V], 16), int(t["ephemeralPrivate" + U], 16)
            head = f"ECDH-KEM 0 {H(g['hashAlg'])} {4 * len(t['dkm'])} 0 2 {ek} {c} x{t['oi']} x{d - 1:056x} x x{e - 1:056x} x"
            if t["testPassed"] or "server static public" in why or "server ephemeral public" in why:
                yield why, f"{head} => " + (f"{ek} {d} x{t['dkm']} {c} x{t['dkm']}" if t["testPassed"] else "fail")

def acvp_rsasve(path):
    """KAS1-basic with a hash function, where the information on party U ends with C."""
    for g, t in cases(path):
        p = t["kdfParameter"]
        if g["scheme"] == "KAS1-basic" and "MAC" not in p["auxFunction"] and t["testPassed"]:
            n, e, P, Q, *key = (int(v, 16) for k, v in t.items() if k[:6] == "server" and k != "serverNonce")
            a, b = f"{p['algorithmId']}{p['l']:08x}{g['iutId']}", g["serverId"] + t["serverNonce"]
            yield g["tgId"], (f"RSASVE-KEM 0 {len(key) - 1} {H(p['auxFunction'])} {p['l']} {e} 112 {P} {Q} x{a} x{b} x x{t['iutZ']} => "
                              f"{n} {e} {' '.join(map(str, key if key[1:] else [n, *key]))} x{t['dkm']} x{t['iutC']} x{t['dkm']}")

def acvp_no_counter(path):
    """One-step derivation without a counter, by a hash function, is Equation 15 with concatenation."""
    for g, t in cases(path):
        p, party = t["kdfParameter"], lambda x: f"x{x['partyId']}{x.get('ephemeralData', '')}"
        if "MAC" not in p["auxFunction"] and t.get("testPassed", True):
            yield p["auxFunction"], (f"KeyCombine-{HASHES[H(p['auxFunction'])]} {p['l']} x{p['z'][:32]} x{p['z'][32:]} x{p['t']} x "
                                     f"{party(t['fixedInfoPartyU'])} {party(t['fixedInfoPartyV'])} x{p['l']:08x} => x{t['dkm']}")

def boringssl_xwing(path):
    """A seed is expanded by SHAKE256 into the randomness of both KEMs. The cases on the encoding of keys are left out."""
    keys = {}
    for record in open(path).read().split("\n\n"):
        r = dict(re.findall(r"^(\w+)(?: = (\S+))?$", record, re.M))
        name = r.get("Key") or r.get("EncapsulateDecapsulate", r.get("Decapsulate", "")).split("/")[0]
        k = keys.setdefault(name, {})
        k.update(r if "Input" not in r else {})
        if "Input" in r:
            x, s = hashlib.shake_256(bytes.fromhex(k["PrivateSeed"])).hexdigest(96), k["Entropy"]
            yield (f"X-Wing x{x[:128]} x{x[128:]} x{s[:64]} x{s[64:]} x{r['Input']} x5c2e2f2f5e5c => " +
                   (f"x{k['RawPublic']} x{k['Ciphertext']} x{k['Secret']} x{r['Output']}" if "Output" in r else "fail"))

FORMATS = {"boringssl-xwing": boringssl_xwing} | {f"acvp-{name}{end}": choose(f) for end, choose in (("", every), ("-first", first)) for name, f in
           (("kem", acvp_kem), ("kc", acvp_kc), ("ecdh-kem", acvp_ecdh), ("rsasve-kem", acvp_rsasve), ("combine", acvp_no_counter))}
