import hashlib, json, re

# The last number of each OID.
ARC = {"SHA2-256": 1, "SHA2-384": 2, "SHA2-512": 3, "SHA2-224": 4, "SHA2-512/224": 5, "SHA2-512/256": 6, "SHA3-224": 7,
       "SHA3-256": 8, "SHA3-384": 9, "SHA3-512": 10, "SHAKE-128": 11, "SHAKE-256": 12}
# Sets that ACVP tests and FIPS 205 does not list: n h d a k lg_w. Only their signatures are verified, since a key
# takes more than 10^8 hashes.
OTHER = {"128-24": "16 22 1 24 6 2", "192-24": "24 21 1 25 9 3", "256-24": "32 21 1 25 12 2"}

def acvp_slhdsa(path):
    for g in json.load(open(path))["testGroups"]:
        p, more = g["parameterSet"], ""
        if p[-6:] in OTHER:
            p, more = p[8:-7], " " + OTHER[p[-6:]]
        for t in g["tests"]:
            x = lambda *ks: " ".join("x" + t.get(k, "").lower() for k in ks)
            if "skSeed" in t:
                if not more:
                    yield p, "keyGen", f"{p}.slh_keygen_internal {x('skSeed', 'skPrf', 'pkSeed')} => {x('sk', 'pk')}"
                continue
            name, ctx = "slh_{}_internal", ""
            if g["signatureInterface"] == "external":
                name, ctx = "slh_{}", " " + x("context")
            if g["preHash"] == "preHash":
                name, ctx = "hash_slh_{}", f"{ctx} {ARC[t['hashAlg']]}"
            verdict = "1" if t.get("testPassed", True) else "fail"
            if "testPassed" in t or more:
                yield p + more, (name, t.get("reason")), \
                    f"{p}.{name.format('verify')}{more} {x('message', 'signature')}{ctx} {x('pk')} => {verdict}"
            else:
                digest = hashlib.sha256(bytes.fromhex(t["signature"])).hexdigest()
                yield p, (name, g["deterministic"]), \
                    f"{p}.{name.format('sign')}# {x('message')}{ctx} {x('sk', 'additionalRandomness')} => x{digest}"

def boringssl_slhdsa(path, sign="slh_sign_internal#", result=lambda x: hashlib.sha256(x).digest(), refused="fail"):
    """In the file for pre-hashing, msg is the digest of a message that is not given, so M' is formed here."""
    p = "SLH-DSA-" + "-".join(re.search(r"_(\w+)_(\w+)_\w+\.txt", path).groups()).replace("sha2", "SHA2").replace("shake", "SHAKE")
    for record in open(path).read().split("\n\n"):
        r = {k: v.lower() for k, v in re.findall(r"^(\w+): ?([\w-]*)", record, re.M)}
        if "seed" in r:
            n = len(r["seed"]) // 3
            yield f"{p}.slh_keygen_internal " + " ".join("x" + r["seed"][i:i + n] for i in (0, n, 2 * n)) + \
                f" => x{r['priv']} x{r['pub']}"
        elif "priv" in r:
            yield f"{p}.{sign} x{r['msg']} x{r['priv']} x{r['entropy']} => x{result(bytes.fromhex(r['sig'])).hex()}"
        elif r:
            if "hash" in r:
                oid = f"06096086480165030402{ARC['SHA2' + r['hash'][3:]]:02x}"
                r["msg"] = f"01{len(r['context']) // 2:02x}{r['context']}{oid}{r['msg']}"
            yield f"{p}.slh_verify_internal x{r['msg']} x{r['sig']} x{r['pub']} => " + \
                (refused if r.get("valid") == "false" else "1")

# Table 2: k and a.
FORS = {"128s": (14, 12), "128f": (33, 6), "192s": (17, 14), "192f": (33, 8), "256s": (22, 14), "256f": (35, 9)}

def botan_slhdsa(path):
    """A signature is given by its digest under SHA-256 or SHA3-256. For FORS, the address gets its type, and the
    message is rewritten so that Algorithm 4 reads the indices that SPHINCS+ 3.1 reads (Appendix A)."""
    for record in open(path).read().split("\n\n"):
        r = {k: v.lower() for k, v in re.findall(r"^(\w+) = (\S+)", record, re.M)}
        if not r:
            continue
        family, size = re.search(r"(sha2|shake)-(\w+)", r.get("SphincsParameterSet") or r["Instance"]).groups()
        p, suffix = f"SLH-DSA-{family.upper()}-{size}", {"sha2": "#", "shake": "#3"}[family]
        x = lambda *ks: " ".join("x" + r[k] for k in ks)
        if "HashedWotsPk" in r:
            yield f"{p}.wots_pkGen {x('SecretSeed', 'PublicSeed', 'Address')} => {x('HashedWotsPk')}"
            yield f"{p}.wots_sign{suffix} {x('Msg', 'SecretSeed', 'PublicSeed', 'Address')} => {x('HashedWotsSig')}"
        elif "Address" in r:
            (k, a), size, old = FORS[size], len(r["Msg"]) // 2, int.from_bytes(bytes.fromhex(r["Msg"]), "little")
            md = sum((old >> a * i) % 2**a << 8 * size - a * (i + 1) for i in range(k)).to_bytes(size, "big").hex()
            more = f"{x('SecretSeed', 'PublicSeed')} x{r['Address'][:32]}00000003{r['Address'][40:48]}{'0' * 16}"
            yield f"{p}.fors_pk {x('Msg')} {more} => {x('PublicKey')}"
            yield f"{p}.fors_sign{suffix} x{md} {more} => {x('HashSig')}"
        elif "sk" in r:
            n = len(r["sk"]) // 4
            yield f"{p}.slh_keygen_internal " + " ".join("x" + r["sk"][i:i + n] for i in (0, n, 2 * n)) + f" => {x('sk', 'pk')}"
            yield f"{p}.PrivateKeyCheck {x('sk')} => {x('sk')}"
            yield f"{p}.slh_sign{suffix} {x('msg')} x {x('sk')} x => {x('HashSigDet')}"
        else:
            yield f"{p}.slh_verify {x('Msg', 'Signature')} x {x('PublicKey')} => {'1' if r['Valid'] == '1' else 'fail'}"
            if r["Valid"] == "1":
                yield f"{p}.slh_sign {x('Msg')} x {x('PrivateKey')} x{r.get('Nonce', '')} => {x('Signature')}"

def every(path):
    return (line for _, _, line in acvp_slhdsa(path))

def first(keep):
    """The shortest case of each kind that keep accepts."""
    def lines(path):
        cases = {}
        for p, kind, line in acvp_slhdsa(path):
            if keep(p, kind, line.split()[0]):
                cases[p, kind] = min(cases.get((p, kind), line), line, key=len)
        return cases.values()
    return lines

# A signature takes 10^5 hashes in the sets that end in f, and millions in those that end in s.
FORMATS = {"acvp-slhdsa": every, "boringssl-slhdsa": boringssl_slhdsa, "botan-slhdsa": botan_slhdsa,
           "acvp-slhdsa-first": first(lambda p, kind, op: "sign" not in op or p[-1] == "f"
                                      or p.endswith("128s") and kind == ("slh_{}", False)),
           "acvp-slhdsa-short-first": first(lambda p, kind, op: "verify" in op or kind == "keyGen" and p[-1] == "f"
                                            or p.endswith("128f") and kind == ("hash_slh_{}", False))}
