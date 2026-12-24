import json, os, re
from common import rsp

def sha_name(s):
    """SHA1, sha512_224, SHA-256 or sha3_256 as the runner writes it."""
    m = re.search(r"sha-?(3_|512_)?(1|224|256|384|512)(?!_?\d)", s, re.I)
    return {None: "SHA-", "3_": "SHA3-", "512_": "SHA-512/"}[m[1]] + m[2]

def cavp_sha2(path):
    name = os.path.basename(path)
    for op in [sha_name(name)] + ["SHA-1-alternate"] * name.startswith("SHA1"):
        records = rsp(path)
        if "Monte" in name:
            seed = next(records)["Seed"]
            for r in records:
                yield f"{op}-monte x{seed} => x{r['MD']}"
                seed = r["MD"]
            continue
        for r in records:
            yield f"{op}-bytes x{r['Msg'][:int(r['Len']) // 4]} => x{r['MD']}"
            if "Short" in name:
                yield f"{op} x{r['Msg']} {r['Len']} => x{r['MD']}"

def rfc_hmac(path, fips=False):
    op = sha_name(os.path.basename(path))
    for r in rsp(path):
        k, m, t = r["Key"], r["Msg"], r["MD"]
        yield f"MAC-{op} x{k} {4 * len(k)} x{m} {4 * len(m)} {4 * len(t)} => x{t}" if fips else \
              f"HMAC-{op} x{k} x{m} => x{t}"

def wycheproof_hmac(path, fips=False):
    op = ("MAC-" if fips else "HMAC-") + sha_name(os.path.basename(path))
    for g in json.load(open(path))["testGroups"]:
        for t in g["tests"]:
            yield f"{op} x{t['key']} x{t['msg']} {g['tagSize']} x{t['tag']} => {1 if t['result'] == 'valid' else 'fail'}"

def wycheproof_hkdf(path):
    op = sha_name(os.path.basename(path))
    for g in json.load(open(path))["testGroups"]:
        for t in g["tests"]:
            out = "x" + t["okm"] if t["result"] == "valid" else "fail"
            yield f"HKDF-{op} x{t['salt']} x{t['ikm']} x{t['info']} {t['size']} => {out}"

def acvp(path):
    j = json.load(open(path))
    return ((g, t) for g in j["testGroups"] for t in g["tests"]), j["algorithm"].replace("HMAC-", "").replace("SHA2", "SHA")

def acvp_sha2(path, kind):
    """The large data tests, on messages of 1 to 8 GiB, are left out."""
    tests, op = acvp(path)
    for g, t in tests:
        if g["testType"] == kind == "AFT":
            yield f"{op} x{t['msg']} {t['len']} => x{t['md']}"
        elif g["testType"] == kind == "MCT":
            seed, size = t["msg"], f" {t['len'] // 8}" * (g["mctVersion"] == "alternate")
            for r in t["resultsArray"]:
                yield f"{op}-monte x{seed}{size} => x{r['md']}"
                seed = r["md"]

def acvp_hmac(path, fips=False):
    tests, op = acvp(path)
    for _, t in tests:
        k, m, mac = t["key"], t["msg"], t["mac"]
        yield f"MAC-{op} x{k} {4 * len(k)} x{m} {4 * len(m)} {4 * len(mac)} => x{mac}" if fips else \
              f"HMAC-{op} x{k} x{m} {4 * len(mac)} => x{mac}"

def acvp_hkdf(path):
    """A test with a wrong output is refused. IKM is z || t, and info is given or is partyU || partyV || l."""
    for g, t in acvp(path)[0]:
        p = t.get("kdfParameter") or t["kdfMultiExpansionParameter"]
        party = lambda x: x["partyId"] + x.get("ephemeralData", "")
        cases = zip(p["iterationParameters"], t["dkms"]) if "dkms" in t else [
            ({"l": p["l"], "fixedInfo": f"{party(t['fixedInfoPartyU'])}{party(t['fixedInfoPartyV'])}{p['l']:08x}"}, t["dkm"])]
        start = f"HKDF-{p['hmacAlg'].replace('SHA2', 'SHA')} x{p['salt']} x{p['z']}{p.get('t', '')}"
        if t.get("testPassed", True):
            yield from (f"{start} x{i['fixedInfo']} {i['l'] // 8} => x{dkm}" for i, dkm in cases)
        if "testPassed" in t:
            yield " ".join([start, *(f"x{i['fixedInfo']} x{dkm}" for i, dkm in cases), "=>", "1" if t["testPassed"] else "fail"])

FORMATS = {"acvp-sha2": lambda p: acvp_sha2(p, "AFT"), "acvp-sha2-monte": lambda p: acvp_sha2(p, "MCT"),
            "acvp-hmac": acvp_hmac, "acvp-hmac-fips": lambda p: acvp_hmac(p, True), "acvp-hkdf": acvp_hkdf,
            "cavp-sha2": cavp_sha2, "rfc-hmac": rfc_hmac, "wycheproof-hmac": wycheproof_hmac,
            "rfc-hmac-fips": lambda p: rfc_hmac(p, True), "wycheproof-hmac-fips": lambda p: wycheproof_hmac(p, True),
            "wycheproof-hkdf": wycheproof_hkdf}
