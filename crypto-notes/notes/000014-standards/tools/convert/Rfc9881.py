from Rfc5480 import tests

def tlv(tag, x):
    n = len(x) // 2
    return tag + (f"{n:02x}" if n < 128 else f"82{n:04x}") + x

def identifier(path):
    return tlv("06", f"6086480165030403{17 + '468'.index(path[path.index('mldsa_') + 6]):02x}")

def wycheproof_mldsa_keys(path):
    """Keys in their formats, and signatures from M' and from mu."""
    oid = identifier(path)
    for g, t in tests(path):
        if "publicKeyDer" in g:
            short = "IncorrectPublicKeyLength" in t["flags"]
            yield f"public x{g['publicKeyDer']} => " + ("fail" if short else f"x{oid} x{g['publicKey']} 1")
        elif "privateKeyPkcs8" not in g:
            continue
        elif "IncorrectPrivateKeyLength" in t["flags"]:
            yield f"private x{g['privateKeyPkcs8']} => fail"
        elif t["result"] == "valid":
            key, rnd, ctx = g["privateKeyPkcs8"], t.get("rnd", "00" * 32), t.get("ctx", "")
            yield f"sign-mu x{key} x{t['mu']} x{rnd} => x{t['sig']}"
            if "msg" in t:
                yield f"sign-internal x{key} x00{len(ctx) // 2:02x}{ctx}{t['msg']} x{rnd} => x{t['sig']}"
                public = tlv("30", tlv("30", oid) + tlv("03", "00" + g["publicKey"]))
                yield f"compute-mu x{public} x{t['msg']} x{ctx} => x{t['mu']}"

def acvp_external_mu(path):
    for g, t in tests(path):
        if g["externalMu"] and g.get("keyFormat") != "seed":
            oid = tlv("06", f"6086480165030403{17 + '468'.index(g['parameterSet'][-2]):02x}")
            key = tlv("30", "020100" + tlv("30", oid) + tlv("04", tlv("04", t["sk"])))
            yield f"sign-mu x{key} x{t['mu']} x{t.get('rnd', '00' * 32)} => x{t['signature']}"

FORMATS = {"wycheproof-mldsa-keys": lambda path: dict.fromkeys(wycheproof_mldsa_keys(path)),
           "acvp-external-mu": acvp_external_mu}
