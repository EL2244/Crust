import json, re
from common import evp, rsp

def aead(k, n, a, alen, p, plen, c, tag, lam, encrypt, valid):
    enc, dec = ("Ascon-AEAD128.enc", "Ascon-AEAD128.dec") if len(k) == 32 else ("ascon-E", "ascon-D")
    if encrypt:
        yield f"{enc} x{k} x{n} x{a} {alen} x{p} {plen} {lam} => x{c} x{tag}"
    yield f"{dec} x{k} x{n} x{a} {alen} x{c} {plen} x{tag} {lam} => {'x' + p if valid else 'fail'}"

def acvp_ascon(path):
    """A last byte that is not whole has its bits at the bottom. A valid record of AEAD runs in both directions."""
    file = json.load(open(path))
    for g in file["testGroups"]:
        for t in g["tests"]:
            if file["mode"] == "AEAD128":
                valid = t.get("testPassed", True)
                yield from aead(t["key"] + t.get("secondKey", ""), t["nonce"], t["ad"], t["adLen"], t["pt"],
                                t["payloadLen"], t["ct"], t["tag"], t["tagLen"], valid, valid)
            else:
                rest = {"Hash256": "", "XOF128": " {outLen}", "CXOF128": " {outLen} x{cs} {csLen}"}[file["mode"]]
                yield f"Ascon-{file['mode']} x{t['msg']} {t['len']}{rest.format(**t)} => x{t['md']}"

def wycheproof_ascon(path):
    for g in json.load(open(path))["testGroups"]:
        for t in g["tests"]:
            valid = t["result"] == "valid"
            yield from aead(t["key"], t["iv"], t["aad"], 4 * len(t["aad"]), t["msg"], 4 * len(t["msg"]), t["ct"],
                            t["tag"], g["tagSize"], valid, valid)

def ascon_c(path):
    mode = {"AEAD": "", "HASH": "Hash256", "XOF": "XOF128", "CXOF": "CXOF128"}[re.search(r"LWC_([A-Z]+)", path)[1]]
    for r in rsp(path):
        if not mode:
            yield from aead(r["Key"], r["Nonce"], r["AD"], 4 * len(r["AD"]), r["PT"], 4 * len(r["PT"]),
                            r["CT"][:-32], r["CT"][-32:], 128, True, True)
        else:
            L, Z = f" {4 * len(r['MD'])}" * (mode != "Hash256"), f" x{r['Z']} {4 * len(r['Z'])}" if "Z" in r else ""
            yield f"Ascon-{mode} x{r['Msg']} {4 * len(r['Msg'])}{L}{Z} => x{r['MD']}"

def openssl_ascon(path):
    """A nonce of another length has no place in the types."""
    for r in evp(path):
        if len(r.get("IV", "")) == 32:
            valid = "Result" not in r
            yield from aead(r["Key"], r["IV"], r["AAD"], 4 * len(r["AAD"]), r["Plaintext"], 4 * len(r["Ciphertext"]),
                            r["Ciphertext"], r["Tag"], 128, valid, valid)

FORMATS = {"ascon-c": ascon_c, "openssl-ascon": openssl_ascon, "acvp-ascon": acvp_ascon, "wycheproof-ascon": wycheproof_ascon,
           "acvp-ascon-short": lambda path: (line for line in acvp_ascon(path) if len(line) < 2000)}
