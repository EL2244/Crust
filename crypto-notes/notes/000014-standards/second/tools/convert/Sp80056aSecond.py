"""Formats for the second text of SP 800-56A. AES-CCM and the derivation without a counter are not in the text, so
their cases test what comes before and after."""
import json, re

SCHEMES = {"dhHybrid1": (2, 2, 0), "fullUnified": (2, 2, 0), "mqv2": (2, 2, 1), "fullMqv": (2, 2, 1),
           "dhEphem": (2, 0, 0), "ephemeralUnified": (2, 0, 0), "dhHybridOneFlow": (1, 2, 0),
           "onePassUnified": (1, 2, 0), "mqv1": (1, 2, 1), "onePassMqv": (1, 2, 1), "dhOneFlow": (1, 1, 0),
           "onePassDh": (1, 1, 0), "dhStatic": (0, 2, 0), "staticUnified": (0, 2, 0)}
word = lambda s: "x" + s.encode().hex()
named = lambda s: word(s.replace("SHA2", "SHA").replace("KMAC-", "KMAC"))
num = lambda *xs: " ".join(str(int(x, 16)) for x in xs)

def cases(path):
    return ((g, t) for g in json.load(open(path))["testGroups"] for t in g["tests"])

def line(op, args, want, passed=True):
    return f"second.{op} {args} => {want}" if passed else f"second.{op}-verify {len(want.split())} {want} {args} => b0"

def mac(kind, key, tag):
    return word(f"CMAC-AES{key}") if kind == "CMAC" else named(kind) + f" {tag}" * ("KMAC" in kind)

def method(g, t, u, v):
    if "oi" in t:
        return f"{word('one')} {named(g['hashAlg'])} 0 0 x{t['oi']}"
    k = t["kdfParameter"]
    before, after = ("".join(f"{k['l']:08x}" if f == "l" else k[f] for f in part.split("||") if f)
                     for part in k["fixedInfoPattern"].split("uPartyInfo||vPartyInfo"))
    info = f"1 x{before} x{u} x{v} x{after}"
    if k["kdfType"] == "twoStep":
        return f"{word('two')} {named(k['macMode'][5:])} x{k['salt']} x{k['iv']} {info}"
    aux = k["auxFunction"]
    rest = f"2 {k['l']} x{k['salt']}" if "KMAC" in aux else f"1 x{k['salt']}" if "MAC" in aux else "0"
    return f"{word('one')} {named(aux)} {rest} {info}"

def kas(path):
    for g, t in cases(path):
        group = g.get("curve") or g.get("domainParameterGenerationMode", "FB")
        domain = f"{word('ffc')} {num(g['p'], g['q'], g['g'])}" if group == "FB" else word(group)
        a, why = int(g["kasRole"] == "responder"), t["testCaseDisposition"]
        public = lambda k, who: [t[f] for f in (f"{k}Public{who}{c}" for c in ("", "X", "Y")) if f in t]
        pair = lambda k: num(t[f"{k}PrivateIut"], *public(k, "Iut")) if public(k, "Iut") else ""
        nonce = lambda who: "".join(v for k, v in t.items() if re.fullmatch(f"(nonce(Dkm|Ephemeral)|(dkm|ephemeral)Nonce){who}", k))
        # Without key derivation the server leaves out the nonce of party U.
        given = lambda who: "x" + nonce(who) if nonce(who) or SCHEMES[g["scheme"]][0] == 0 == a ^ (who == "Server") else ""
        view = " ".join([pair("static"), pair("ephemeral"), given("Iut"), num(*public("static", "Server")),
                         num(*public("ephemeral", "Server")), given("Server")])
        kc, role = (g.get(x) or g.get(y, "none") for x, y in
                    (("keyConfirmationDirection", "kcType"), ("keyConfirmationRole", "kcRole")))
        provider = a ^ (role == "recipient")
        d = {"none": 0, "unilateral": 1 + provider, "bilateral": 3}[kc]
        head = "{} {} {} {} ".format(domain, *SCHEMES[g["scheme"]]) + f"{d} {a} {int(group == 'FB')}"
        order = lambda mine, theirs: (theirs, mine) if a else (mine, theirs)
        data = "x{} x{}".format(*order(*("".join(public("ephemeral", w)) or nonce(w) for w in ("Iut", "Server"))))
        z = f"{head} {4 * len(t['z'])} {word('Z')} {view}"
        if "g" in g and group != "FB" and a == 0 and "ephemeralPrivateIut" in t:
            yield line("pair", f"{domain} {4 * len(g['q']) - 1} {pair('ephemeral')}", "1 1")
        if "IUT static" in why:
            yield line("validate", f"{domain} 1 {num(*public('static', 'Iut'))}", "fail 3")
            continue
        if "detect" in why:
            yield line("actions", z, "fail 3")
            continue
        yield line("actions", z, f"x{t['z']} {data}", not ("Z value" in why and "oi" in t or why == "failChangedZ"))
        if "dkm" not in t:
            continue
        u, v = order(t.get("idIut") or g.get("idIut") or g["iutId"], g.get("idServer") or g["serverId"])
        m = g.get("macConfiguration", g)
        key, bits, tag, length = m["keyLen"], m["macLen"], t.get("tag") or t["tagIut"], 4 * len(t["dkm"])
        confirm = f"{mac(m['macType'], key, bits)} {key} {bits} x{u} x{v} x x"
        if "NoCounter" in g.get("kdfConfiguration", {}).get("kdfType", ""):
            if t["testPassed"]:
                yield line("tag", f"{confirm} {d} {provider} x{t['macKey']} {data}", f"x{t['macData']} x{tag}")
            continue
        kdm = method(g, t, u, v)
        if t["testPassed"] or "DKM value" in why:
            yield line("actions", f"{head} {length} {kdm} {view}", f"x{t['dkm']} {data}", t["testPassed"])
        # A change of the keying material can lie beyond MacKey and leave the tag as it is.
        if d and m["macType"] != "AES-CCM" and not ("DKM value" in why and length > key):
            args = f"{head} {confirm} {length - key} {kdm} {view}"
            if role == "provider":
                yield line("provide", args, f"x{tag}", t["testPassed"])
            else:
                yield line("accept", f"{args} x{tag}", f"x{t['dkm'][key // 4:]}" if t["testPassed"] else "fail 6")
            if t["testPassed"]:
                yield line("MacData", f"{args} {provider}", f"x{t['macData']}")

def kc(path):
    for g, t in cases(path):
        a = int(g["kasRole"] == "responder")
        provider = a ^ (g["keyConfirmationRole"] == "recipient")
        u, v = (t["macDataIut"], t["macDataServer"])[::1 - 2 * a]
        d = 3 if g["keyConfirmationDirection"] == "bilateral" else 1 + provider
        yield line("tag", f"{mac(g['keyAgreementMacType'], g['keyLen'], g['macLen'])} {g['keyLen']} {g['macLen']} "
                   f"x{u['partyId']} x{v['partyId']} x x {d} {provider} x{t['macKey']} x{u.get('ephemeralData', '')} "
                   f"x{v.get('ephemeralData', '')}", f"x{t['macData']} x{t['tag']}")

def cdh(path):
    for g, t in cases(path):
        yield line("DH", f"{word(g['curve'])} {num(t['privateIut'], t['publicServerX'], t['publicServerY'])}", "x" + t["z"])
        yield line("pair", f"{word(g['curve'])} 999 {num(t['privateIut'], t['publicIutX'], t['publicIutY'])}", "1 1")

def safe(path):
    for g, t in cases(path):
        args = f"{word(g['safePrimeGroup'])} 2047 {num(t['x'], t['y'])}"
        yield line("pair", args, "1 1" if t.get("testPassed", True) else "1 0")

def keyver(path):
    for g, t in cases(path):
        q = num(t["qx"], t["qy"])
        yield line("validate", f"{word(g['curve'])} 1 {q}", q if t["testPassed"] else "fail 3")

def cavp(path):
    curves, r = {}, {}
    for l in map(str.strip, open(path)):
        if m := re.fullmatch(r"\[(E[A-E])\]", l):
            section = m[1]
        elif m := re.fullmatch(r"\[Curve selected: +(\S+)\]", l):
            curves[section] = m[1]
        elif m := re.fullmatch(r"\[(\w+) - SHA(\d+)\]", l):
            curve, sha = curves.get(m[1]), m[2]
        elif m := re.fullmatch(r"(\w+) ?= ?(.*)", l):
            r[m[1]] = m[2]
        if not l.startswith("Result"):
            continue
        ecc, why = "dsIUT" in r, r["Result"]
        domain = word(curve) if ecc else f"{word('ffc')} {num(r['P'], r['Q'], r['G'])}"
        key = lambda who: num(r[f"Qs{who}x"], r[f"Qs{who}y"]) if ecc else num(r[f"Ystat{who}"])
        secret = num(r["dsIUT" if ecc else "XstatIUT"])
        if "PKV" in why:
            yield line("validate", f"{domain} 1 {key('CAVS' if 'CAVS' in why else 'IUT')}", "fail 3")
            continue
        yield line("pair", f"{domain} 999 {secret} {key('IUT')}", "1 1", "prikey" not in why)
        yield line("DH", f"{domain} {secret} {key('CAVS')}", "x" + r["Z"], "Z changed" not in why and "prikey" not in why)
        if "DKM" in r and (why[0] == "P" or "DKM" in why):
            a = int("NonceDKMCAVS" in r)
            nonce = "x" + r["NonceDKMCAVS" if a else "NonceDKMIUT"]
            yield line("actions", f"{domain} 0 2 0 0 {a} 0 {4 * len(r['DKM'])} {word('one')} {word('SHA-' + sha)} 0 0 x{r['OI']} "
                       f"{secret} {key('IUT')} {nonce * (1 - a)} {key('CAVS')} {nonce * a}", f"x{r['DKM']} {nonce} x", why[0] == "P")

def wycheproof(path):
    for g in json.load(open(path))["testGroups"]:
        curve = word("P-" + g["curve"][4:7])
        for t in g["tests"]:
            p = t["public"]
            if p[:2] == "04" and len(p) % 4 == 2:
                q = num(p[2:len(p) // 2 + 1], p[len(p) // 2 + 1:])
                yield (line("DH", f"{curve} {num(t['private'])} {q}", "x" + t["shared"]) if t["result"] == "valid" else
                       line("validate", f"{curve} 0 {q}", "fail 3"))

FORMATS = {"second-" + f.__name__: f for f in (kas, kc, cdh, safe, keyver, cavp)} | {"second-ecdh": wycheproof}
