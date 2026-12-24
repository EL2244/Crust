import json, re

# The last arc of the OID under 2.16.840.1.101.3.4.2.
ARC = {"SHA2-256": 1, "SHA2-384": 2, "SHA2-512": 3, "SHA2-224": 4, "SHA2-512/224": 5, "SHA2-512/256": 6,
       "SHA3-224": 7, "SHA3-256": 8, "SHA3-384": 9, "SHA3-512": 10, "SHAKE-128": 11, "SHAKE-256": 12}
ZERO = "x" + "00" * 32

def tests(path):
    x = lambda d: {k: "x" + v.lower() if isinstance(v, str) and re.fullmatch("[0-9a-fA-F]*", v) else v
                   for k, v in d.items()}
    for group in json.load(open(path))["testGroups"]:
        yield from ((x(group), x(t)) for t in group["tests"])

def acvp_mldsa(path):
    for g, t in tests(path):
        p = g["parameterSet"]
        if "signature" not in t:
            yield p, f"{p}.KeyGen_internal {t['seed']} => {t['pk']} {t['sk']}"
            continue
        external, σ = g["signatureInterface"] == "external", t["signature"]
        suffix, M = ("_mu", t["mu"]) if g["externalMu"] else ("" if external else "_internal", t["message"])
        more = [t.get("context")] * external + [str(ARC.get(t["hashAlg"]))] * (g["preHash"] == "preHash")
        # The kinds: each parameter set with pure signatures, each other interface, the cases of Algorithm 4,
        # and contexts of 255 bytes.
        shown = t["hashAlg"] in ("SHA2-256", "SHA2-512", "SHAKE-128") and t["hashAlg"]
        kind = p if g["preHash"] == "pure" else (suffix, shown)
        kind = g["preHash"] if len(t.get("context", "")) == 511 else kind
        if "testPassed" in t:
            passed = t["testPassed"]
            yield (kind, passed), " ".join([f"{p}.Verify{suffix}", t["pk"], M, σ, *more, "=>", str(+passed)])
        else:
            sk = t["seed"] if g.get("keyFormat") == "seed" else t["sk"]
            rnd = t["rnd"] if not g["deterministic"] else "0" if external else ZERO
            yield kind, " ".join([f"{p}.Sign{suffix}", sk, M, *more, rnd, "=>", σ])

def acvp_mldsa_parts(path):
    """The first key through Algorithm 1, failures of the random bit generator, and contexts that are too long."""
    g, t = next(tests(path))
    p = g["parameterSet"]
    yield f"{p}.KeyGen {t['seed']} => {t['pk']} {t['sk']}"
    yield f"{p}.KeyGen fail => fail"
    for PH in ("", " 1"):
        yield f"{p}.Sign {t['sk']} x x{PH} fail => fail"
        yield f"{p}.Sign {t['sk']} x x{'00' * 256}{PH} 0 => fail"

def wycheproof_mldsa(path):
    p = json.load(open(path))["algorithm"]
    for g, t in tests(path):
        kind, valid, ctx = re.sub(r"\d+", "", t["comment"]), t["result"] == "valid", t.get("ctx", "x")
        if g["type"] == "MlDsaVerify":
            yield (kind, valid), f"{p}.Verify {g['publicKey']} {t['msg']} {t['sig']} {ctx} => {+valid}"
            continue
        # The standard does not ask a signer to refuse a private key with s1 or s2 out of range.
        if "InvalidPrivateKey" in t["flags"]:
            continue
        sk, σ = g.get("privateKey", g.get("privateSeed")), t["sig"] if valid else "fail"
        if "msg" in t:
            yield kind, f"{p}.Sign {sk} {t['msg']} {ctx} {t.get('rnd', 0)} => {σ}"
        if "mu" in t:
            yield kind if "msg" not in t else "mu", f"{p}.Sign_mu {sk} {t['mu']} {t.get('rnd', ZERO)} => {σ}"

def kat_mldsa(path):
    p = "ML-DSA-" + re.search(r"_(\d\d)_", path)[1]
    for record in open(path).read().split("count = ")[1:]:
        r = dict(re.findall(r"(\w+) = (\w+)", record))
        σ = r["sm"][:-len(r["msg"])]
        yield f"{p}.KeyGen x{r['xi']} => x{r['pk']} x{r['sk']}"
        yield f"{p}.Sign x{r['sk']} x{r['msg']} x{r['ctx']} 0 => x{σ}"
        yield f"{p}.Verify x{r['pk']} x{r['msg']} x{σ} x{r['ctx']} => 1"

def boringssl_mldsa(path):
    """The signatures are deterministic, on the message as M'."""
    p = "ML-DSA-" + re.search(r"_(\d\d)_", path)[1]
    for record in open(path).read().split("\n\n"):
        r = {k: "x" + v.lower() for k, v in re.findall(r"^(\w+): (\w*)", record, re.M)}
        if "seed" in r:
            yield f"{p}.KeyGen_internal {r['seed']} => {r['pub']} {r['priv']}"
        elif r:
            yield f"{p}.Sign_internal {r['sk']} {r['message']} {ZERO} => {r['signature']}"

def every(cases):
    return lambda path: (line for _, line in cases(path))

def first(cases):
    """The shortest case of each kind."""
    return lambda path: dict(sorted(cases(path), key=lambda c: -len(c[1]))).values()

FORMATS = {"acvp-mldsa": every(acvp_mldsa), "acvp-mldsa-first": first(acvp_mldsa),
           "wycheproof-mldsa": every(wycheproof_mldsa), "wycheproof-mldsa-first": first(wycheproof_mldsa),
           "acvp-mldsa-parts": acvp_mldsa_parts, "kat-mldsa": kat_mldsa,
           "boringssl-mldsa": boringssl_mldsa}
