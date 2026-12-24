"""Formats for SP 800-56B. The arguments are described in lean/Run/Sp80056b.lean."""
import math, re
import Rfc8017
from Sp80056a import H, auxiliary, cases, mac, x

HASHES = ["SHA-1", "SHA-224", "SHA-256", "SHA-384", "SHA-512", "SHA-512/224", "SHA-512/256",
          "SHA3-224", "SHA3-256", "SHA3-384", "SHA3-512"]
FORMAT = ["basic", "prime-factor", "crt"]

def formats(n, e, p, q, d, crt):
    """The key in the formats that a record gives. A record in the CRT format lacks d, which is computed."""
    n, e, p, q = (int(v, 16) for v in (n, e, p, q))
    if d:
        return f"{n} {e}", [f"0 {n} {int(d, 16)}", f"1 {p} {q} {int(d, 16)}"]
    return f"{n} {e}", [f"2 {n} {e} {pow(e, -1, math.lcm(p - 1, q - 1))} {p} {q} " + " ".join(map(x, crt))]

def validation(public, keys, method=""):
    """Each key passes the method of its family and that for an unknown family."""
    n, e = map(int, public.split())
    for key in keys:
        for head, extra in ("pkv", ""), *[("rsakpv1", f" {e}")] * ("1" in method), *[("rsakpv2", f" {e.bit_length()}")] * ("2" in method):
            for recovery in (" fail", " 60 " + " ".join(map(str, range(60)))) if key[0] == "0" else ("",):
                yield f"{head}-{FORMAT[int(key[0])]} 2 112 {n.bit_length()}{extra} {public} {key[2:]}{recovery} => 1"

def schemes(path):
    for g, t in cases(path):
        U, V = ("iut", "server") if g["kasRole"] == "initiator" else ("server", "iut")
        key = {who: formats(*(t.get(who + k) for k in "NEPQD"), [t.get(who + k) for k in ("Dmp1", "Dmq1", "Iqmp")])
               for who in (U, V) if who + "N" in t}
        for public, keys in key.values():
            yield from validation(public, keys, g["keyGenerationMethod"][:7])
        valid, scheme, confirmed = t["testPassed"], g["scheme"][:4], "macConfiguration" in g
        CU, other = t[U + "C"], t.get(V + "C") or t.get(V + "Nonce", "")
        if confirmed:
            m = g["macConfiguration"]
            text = f"{0 if scheme == 'KAS1' else 5} {x(g[U + 'Id'])} {x(g[V + 'Id'])} {x(CU)} {x(other)} fail"
            check = f"{mac(m['macType'], m['keyLen'], m['macLen'])} {text}"
            if valid:
                yield f"format {text} => {x(t['macData'])}"
        if scheme == "KTS-":
            h = HASHES.index(Rfc8017.name(g["ktsConfiguration"]["hashAlg"]))
            parts = {**t["ktsParameter"], "": "", "l": f"{g['l']:08x}", "uPartyInfo": g[U + "Id"], "vPartyInfo": g[V + "Id"]}
            A = "".join(parts[k] for k in g["ktsConfiguration"]["associatedDataPattern"].split("||"))
            yield from (f"DECRYPT {h} {h} {K} {x(CU)} {x(A)} => {x(t['dkm'])}" for K in key[V][1])
            yield f"KTS-confirm {m['keyLen'] // 8} {x(t['dkm'])} 2 {check} => {x(t['tag'])}"
            yield f"KTS-confirm {m['keyLen'] // 8} {x(t['dkm'])} 3 {check} {x(t['tag'])} => {x(t['dkm'][m['keyLen'] // 4:])}"
            continue
        if p := t.get("kdfParameter"):
            parts = {**p, "l": f"{p['l']:08x}", "uPartyInfo": g[U + "Id"], "vPartyInfo": "|"}
            a, b = "".join(parts[k] for k in p["fixedInfoPattern"].split("||")).split("|")
            method = f"{x(g[V + 'Id'])} {dict(oneStep=2, twoStep=4)[p['kdfType']]} {p['l']} {x(a)} {x(b)} " + (
                f"{H(p['macMode'][5:])} {x(p['salt'])} {x(p['iv'])} {p['counterLen']}" if p["kdfType"] == "twoStep" else
                auxiliary(p["auxFunction"], p["l"], p.get("salt")))
        else:
            method = f"x 0 {4 * len(t['z'])}"
        ends = [(f"1 {x(t.get('dkm') or t['z'])}", int(valid or "DKM" not in t["testCaseDisposition"] and confirmed))]
        if confirmed and "DKM" not in t["testCaseDisposition"]:
            ends.append((f"3 {check} {x(t['tag'])}", x(t["dkm"][m["keyLen"] // 4:]) if valid else "fail"))
        if not (valid or p):  # the secrets of the record are changed, and a part of z differs from what V recovers
            yield from (f"KAS1-V {K} {x(CU)} x x 0 {4 * len(CU)} 1 {x(t['z'][:len(CU)])} => 0" for K in key[V][1])
            continue
        for end, result in ends:
            if scheme == "KAS1":
                yield f"KAS1-U {key[V][0]} 1 {x(t[U + 'Z'])} {x(other)} {method} {end} => {x(CU)} {result}"
                yield from (f"KAS1-V {K} {x(CU)} {x(other)} {method} {end} => {result}" for K in key[V][1])
            else:
                for a, b, mine, theirs in (U, V, CU, other), (V, U, other, CU):
                    yield from (f"KAS2-{'UV'[a == V]} {K} {key[b][0]} 1 {x(t[a + 'Z'])} {x(theirs)} {method} {end} => "
                                f"{x(mine)} {result}" for K in key[a][1])

def confirmation(path):
    """The records for key confirmation, in the formats of KAS2."""
    for g, t in cases(path):
        initiator = g["kasRole"] == "initiator"
        U, V = (t["macDataIut"], t["macDataServer"])[::1 if initiator else -1]
        place = 1 + 2 * (g["keyConfirmationDirection"] == "bilateral") + (initiator == (g["keyConfirmationRole"] == "provider"))
        text = f"{place} {x(U['partyId'])} {x(V['partyId'])} {x(U.get('ephemeralData', ''))} {x(V.get('ephemeralData', ''))} fail"
        check = f"{mac(g['keyAgreementMacType'], g['keyLen'], g['macLen'])} {text}"
        yield f"format {text} => {x(t['macData'])}"
        yield f"KTS-confirm {g['keyLen'] // 8} {x(t['macKey'])} 2 {check} => {x(t['tag'])}"
        yield f"KTS-confirm {g['keyLen'] // 8} {x(t['macKey'])} 3 {check} {x(t['tag'])} => x"

def primitive(path):
    for g, t in cases(path):
        for r in t.get("resultsArray", [t]):
            c, m = r.get("ct") or r["cipherText"], r.get("pt") or r.get("plainText")
            if r["testPassed"]:
                yield f"RSAEP {x(r['n'])} {x(r['e'])} {x(m)} => {int(c, 16)}"
            if "p" not in r:
                yield from [f"RSADP 0 {x(r['n'])} 1 {x(c)} => fail"] * (not r["testPassed"])
                continue
            public, keys = formats(*(r[k] for k in "nepqd"), [r[k] for k in ("dmp1", "dmq1", "iqmp")])
            yield from validation(public, keys, "2")
            yield from (f"RSADP {K} {x(c)} => {int(m, 16) if r['testPassed'] else 'fail'}" for K in keys)

def generation(path):
    """The factors are those of the record. Where FIPS 186 refuses them, so does the validation of a key made of them."""
    for g, t in cases(path):
        e, p, q = (int(t[k] or "0", 16) for k in "epq")
        if t.get("testPassed", True):
            public, keys = formats(*(t[k] for k in "nepqd"), [t[k] for k in ("dmp1", "dmq1", "iqmp")])
            yield from validation(public, keys, "12")
            out = " ".join(str(int(v[1:], 16)) if v[0] == "x" else v for v in keys[0][2:].split())
            yield f"rsakpg1-crt 112 {g['modulo']} {e} 2 1 {p} {q} => {public} {out}"
            yield f"rsakpg2-crt 112 {g['modulo']} {e.bit_length()} 2 1 {e} 1 {e} {p} {q} => {public} {out}"
        elif q and math.gcd(e, l := math.lcm(p - 1, q - 1)) == 1:
            yield f"pkv-prime-factor 2 112 {g['modulo']} {p * q} {e} {p} {q} {pow(e, -1, l)} => 0"

def oaep(convert):
    """The lines for OAEP among those for RFC 8017. Decryption is defined for moduli of 256 bytes or more, and
    refuses the ciphertexts 0, 1 and n - 1."""
    def lines(path):
        for line in convert(path):
            if m := re.fullmatch(r"RSAES-OAEP-(\w+)-MGF1-(SHA3?-[\d/]+)-(SHA3?-[\d/]+) (.*) => (.*)", line):
                strings = [v for v in m[4].split() if v[0] == "x"]
                key = [int(v) for v in m[4].split() if v[0] != "x"]
                head = f"{m[1]} {HASHES.index(m[3])} {HASHES.index(m[2])}"
                if m[1] == "ENCRYPT":
                    yield f"{head} {key[0]} {key[1]} {strings[0]} x {strings[1]} => {m[5]}"
                elif len(key) in (2, 5):
                    n = key[0] * key[1] if key[2:] else key[0]
                    K = f"2 {n} 1 1 " * (len(key) == 5) + "0 " * (len(key) == 2) + " ".join(map(str, key))
                    result = m[5] if 1 < int("0" + strings[0][1:], 16) < n - 1 else "fail"
                    yield f"{head} {K} {strings[0]} {(strings + ['x'])[1]} => {result if n.bit_length() > 2040 else 'fail fail'}"
            elif line.startswith("MGF1-SHA-1 "):
                yield "MGF 0" + line[10:]
    return lines

FORMATS = {"acvp-ifc": schemes, "acvp-ifc-kc": confirmation, "acvp-ifc-primitive": primitive,
           "acvp-ifc-keys": generation, "ifc-laboratories": oaep(Rfc8017.laboratories), "ifc-wycheproof": oaep(Rfc8017.wycheproof)}
