"""Formats for SP 800-56A. AES-CCM, which Revision 3 does not approve for key confirmation, is left out: of such a
case only the keying material is checked. The arguments are described in lean/Run/Sp80056a.lean."""
import json, re
from Sp800186 import NAMES

HASHES = ["SHA-1", "SHA-224", "SHA-256", "SHA-512/224", "SHA-512/256", "SHA-384", "SHA-512",
          "SHA3-224", "SHA3-256", "SHA3-384", "SHA3-512"]
H = lambda name: HASHES.index(re.sub(r"^SHA(\d{3}|1)$", r"SHA-\1", name.replace("SHA2-", "SHA-")))
SAFE = [f"{g}{b}" for g in ("MODP-", "ffdhe") for b in (2048, 3072, 4096, 6144, 8192)]
# Whether U and V have a static key pair and an ephemeral one, and the first format of MacData.
C2E2S, C2E0S, C1E2S, C1E1S, C0E2S = ("se", "se", 0), ("e", "e", None), ("se", "s", 4), ("e", "s", 7), ("s", "s", 9)
SCHEMES = {"dhHybrid1": C2E2S, "mqv2": C2E2S, "fullUnified": C2E2S, "fullMqv": C2E2S, "dhEphem": C2E0S,
           "ephemeralUnified": C2E0S, "dhHybridOneFlow": C1E2S, "mqv1": C1E2S, "onePassUnified": C1E2S,
           "onePassMqv": C1E2S, "dhOneFlow": C1E1S, "onePassDh": C1E1S, "dhStatic": C0E2S, "staticUnified": C0E2S}
x = lambda s: "x" + "0" * (len(s) % 2) + s
cases = lambda path: ((g, t) for g in json.load(open(path))["testGroups"] for t in g["tests"])

def auxiliary(name, L, salt):
    """The place among the options of SP 800-56C, and their parameters."""
    if "KMAC" in name:
        return f"{22 + ('256' in name)} 2 {L} {x(salt)}"
    return f"{11 + H(name[5:])} 1 {x(salt)}" if "HMAC" in name else f"{H(name)} 0"

def mac(name, key, tag):
    if "KMAC" in name:
        return f"{11 + ('256' in name)} {key} {tag} x4b43 {tag}"
    return f"{H(name[5:])} {key} {tag}" if "HMAC" in name else f"{11 + key // 64} {tag}"

def keys(scheme, initiator, domain, partial, own, other, nonce):
    """The operation and its keys. own and other map "s" and "e" to the private key and the public key."""
    U, V, _ = SCHEMES[scheme]
    mine, theirs = (U, V) if initiator else (V, U)
    head = scheme + ("" if U == V and "e" in U else "-U" if initiator else "-V")
    head = f"{head}-{domain}" if domain[1] == "-" else f"ffc-{head} {domain}"
    return " ".join([head, *[str(partial)] * ("e" in theirs), *(own["s"] if "s" in mine else []),
                     *(other["s"][1:] if "s" in theirs else []), *(own["e"] if "e" in mine else []),
                     *(other["e"][1:] if "e" in theirs else []), *[x(nonce)] * (U == "s")])

def acvp(path):
    for g, t in cases(path):
        scheme, initiator, valid = g["scheme"], g["kasRole"] == "initiator", t["testPassed"]
        mode = g.get("curve") or g.get("domainParameterGenerationMode", "")
        domain = mode if mode[1:2] == "-" else f"b {SAFE.index(mode)}" if mode in SAFE else " ".join(x(g[k]) for k in "pqg")
        public = lambda k, who: [t[f"{k}Public{who}{c}"] for c in ("", "X", "Y") if f"{k}Public{who}{c}" in t]
        party = lambda who: {k[0]: [x(v) for v in [t[f"{k}Private{who}"], *public(k, who)]]
                             for k in ("static", "ephemeral") if f"{k}Private{who}" in t}
        U, V = ("Iut", "Server") if initiator else ("Server", "Iut")
        pick = lambda *names: next((t[k] for k in names if k in t), "")
        nonce = pick("dkmNonce" + U, "nonceDkm" + U)
        data = lambda who: "".join(public("ephemeral", who)) or pick("ephemeralNonce" + who, "nonceEphemeral" + who)
        ID = {"Iut": g.get("iutId") or t.get("idIut") or g["idIut"] if g["kasMode"] != "noKdfNoKc" else "",
              "Server": g.get("serverId") or g.get("idServer")}
        head = keys(scheme, initiator, domain, int("partialVal" in g.get("function", "")), party("Iut"), party("Server"), nonce)
        if g["kasMode"] == "noKdfNoKc":
            yield f"{head} " + (f"1 0 {H(g['hashAlg'])} 1 {x(t['hashZIut'])}" if "hashZIut" in t else
                                f"0 {4 * len(t['z'])} 1 {x(t['z'])}") + f" => {int(valid)}"
            continue
        if "oi" in t:
            a, b = t["oi"].split(nonce) if nonce in t["oi"] and nonce else (t["oi"], "")
            method, name, key, tag = f"2 {g['keyLen']} {x(a)} {x(b)} {H(g['hashAlg'])} 0", g["macType"], g["keyLen"], g["macLen"]
            direction, role = g["kcType"], g["kcRole"]
        else:
            p, m = t["kdfParameter"], g["macConfiguration"]
            parts = {**p, "l": f"{p['l']:08x}", "uPartyInfo": ID[U] + data(U) + "|", "vPartyInfo": ID[V] + data(V)}
            a, b = "".join(parts[k] for k in p["fixedInfoPattern"].split("||")).split("|")
            method = f"{dict(oneStep=2, oneStepNoCounter=3, twoStep=4)[p['kdfType']]} {p['l']} {x(a)} {x(b)} " + (
                f"{H(p['macMode'][5:])} {x(p['salt'])} {x(p['iv'])} {p['counterLen']}" if p["kdfType"] == "twoStep" else
                auxiliary(p["auxFunction"], p["l"], p.get("salt")))
            name, key, tag = m["macType"], m["keyLen"], m["macLen"]
            direction, role = g["keyConfirmationDirection"], g["keyConfirmationRole"]
        if g["kasMode"] == "kdfNoKc":
            text = f"17 x{b'Standard Test Message'.hex()}{t['nonceNoKc']}"
        else:
            place = SCHEMES[scheme][2] + 2 * (direction == "bilateral") + (initiator != (role == "provider"))
            text = f"{place} {x(ID[U])} {x(ID[V])} {x(data(U) or nonce)} {x(data(V))} x"
        if valid:
            yield f"{head} 0 {4 * len(t['z'])} 0 => {x(t['z'])}"
            yield f"MacData {text} => {x(t['macData'])}"
        if "DKM value changed" in t["testCaseDisposition"] and "oi" not in t:  # perhaps outside MacKey
            yield f"{head} {method} 1 {x(t['dkm'])} => 0"
        elif "CCM" not in name:
            yield (f"{head} {method} 3 {mac(name, key, tag)} {text} {x(pick('tag', 'tagIut'))} => "
                   + (x(t["dkm"][key // 4:]) if valid else "fail"))
        elif valid or "public key" in t["testCaseDisposition"]:
            yield f"{head} {method} 0 => {x(t['dkm']) if valid else 'fail'}"

def acvp_component(path):
    for g, t in cases(path):
        for a, b in ("Iut", "Server"), ("Server", "Iut"):
            yield f"CDH-{g['curve']} {x(t['private' + a])} {x(t[f'public{b}X'])} {x(t[f'public{b}Y'])} => {x(t['z'])}"

def acvp_confirmation(path):
    for g, t in cases(path):
        provider = g["keyConfirmationRole"] == "provider"
        P, R = (t["macDataIut"], t["macDataServer"])[::1 if provider else -1]
        place = 13 + 2 * (g["keyConfirmationDirection"] == "bilateral") + ((g["kasRole"] == "initiator") != provider)
        text = f"{place} {x(P['partyId'])} {x(R['partyId'])} {x(P.get('ephemeralData', ''))} {x(R.get('ephemeralData', ''))} x"
        yield f"MacData {text} => {x(t['macData'])}"
        yield f"confirm {x(t['macKey'])} 2 {mac(g['keyAgreementMacType'], g['keyLen'], g['macLen'])} {text} => {x(t['tag'])}"

def acvp_safe_primes(path):
    for g, t in cases(path):
        yield f"ffc-key b {SAFE.index(g['safePrimeGroup'])} {x(t['x'])} {x(t['y'])} => {int(t.get('testPassed', True))}"

def cavp(path):
    """dhStatic and the static unified model. The files for RFC 5114 have no hash values."""
    text, initiator = open(path).read(), "resp" not in path
    for part in re.split(r"\n\[(?=\w\w - SHA|A\.)", "\n" + text)[1:]:
        about = text[text.find(f"[{part[:2]}]"):]
        find = lambda pattern, where=about: re.search(pattern, where)[1]
        domain = find(r"selected: +(\S+)\]") if "ECC" in path else " ".join(x(find(rf"\n{k} = (\w+)", part)) for k in "PQG")
        for case in part.split("COUNT")[1:]:
            r = dict(re.findall(r"(\w+) = (\w+)", case))
            party = lambda who: {"s": [x(r[k + who + c]) for k, c in (("Xstat", ""), ("Ystat", ""), ("ds", ""), ("Qs", "x"),
                                                                       ("Qs", "y")) if k + who + c in r]}
            nonce = r.get("NonceDKMIUT") or r.get("NonceDKMCAVS") or ""
            head = keys("staticUnified" if "ECC" in path else "dhStatic", initiator, domain, 0, party("IUT"), party("CAVS"), nonce)
            valid = r["Result"] == "P"
            if "OI" in r:
                key, tag = find(r"KeySize\D*(\d+)"), find(r"Tag length\D*(\d+)")
                a, b = r["OI"].split(nonce) if nonce in r["OI"] else (r["OI"], "")
                yield (f"{head} 2 {key} {x(a)} {x(b)} {H(part[5:part.index(']')])} 0 3 {H('SHA512')} {key} {tag} "
                       f"17 x{b'Standard Test Message'.hex()}{r['Nonce']} {x(r['CAVSTag'])} => {'x' if valid else 'fail'}")
            elif "CAVSHashZZ" in r:
                yield f"{head} 1 0 {H(part[5:part.index(']')])} 1 {x(r['CAVSHashZZ'])} => {int(valid)}"
            else:
                yield f"{head} 0 {4 * len(r['Z'])} 0 => {x(r['Z'])}"

def wycheproof(path):
    """Each case with full and with partial validation, which agree on curves of prime order."""
    for g, t in cases(path):
        if t["result"] != "acceptable" or "CompressedPublic" in t["flags"]:
            for partial in 0, 1:
                yield (f"encoded-{NAMES[g['curve']]} {partial} {x(t['private'])} {x(t['public'])} 0 {4 * len(t['shared'])} 0 => "
                       + ("fail" if t["result"] == "invalid" else x(t["shared"])))

FORMATS = {"acvp-kas": acvp, "acvp-kas-component": acvp_component, "acvp-kas-kc": acvp_confirmation,
           "acvp-safe-primes": acvp_safe_primes, "cavp-kas": cavp, "wycheproof-ecpoint": wycheproof}
