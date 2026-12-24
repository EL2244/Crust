import hashlib, json, os, re
from common import rsp

def name(s):
    """SHA1, sha224, SHA2-512/256, SHA3-256 or shake-128 as the runner writes it."""
    s = s.upper().replace("SHA2-", "SHA-").replace("SHAKE-", "SHAKE")
    return re.sub(r"^SHA(1|\d\d\d)$", r"SHA-\1", s)

def pkcs1(op, h):
    return f"RSASSA-PKCS1-V1_5-{op}-{re.sub('[-/]', '', name(h)).lower()}-{name(h)}"

def masked(op, h, mgf):
    return f"{op}-{name(mgf) if 'shake' in mgf.lower() else 'MGF1-' + name(mgf)}-{name(h)}"

def ints(*hexes):
    return " ".join(str(int(h, 16)) for h in hexes)

def parts(x):
    """The encodings inside a constructed DER encoding, or the contents of a primitive one."""
    def split(x):
        n = x[1] - 128 if x[1] > 127 else 0
        end = 2 + n + (int.from_bytes(x[2:2 + n], "big") if n else x[1])
        return x[2 + n:end], x[:end], x[end:]
    contents, out = split(x)[0], []
    while contents and x[0] & 32:
        _, one, contents = split(contents)
        out.append(one)
    return out if x[0] & 32 else contents

def options(h, mgf):
    """What the runner prints for a hash function and MGF1."""
    H = lambda s, x: hashlib.new(name(s).replace("SHA-", "sha").replace("/", "_"), x).digest()
    return f"x{H(h, b'').hex()} x{(H(mgf, bytes(4)) + H(mgf, bytes([0, 0, 0, 1])))[:40].hex()}"

def laboratories(path):
    """The files of RSA Laboratories, and those in their format."""
    base, f, key = os.path.basename(path), {}, None
    h, mgf = re.findall(r"sha\d+", base)[::-1] or ["sha1", "sha1"]
    for line in open(path).read().splitlines() + ["#"]:
        if not line.startswith("#"):
            if key and re.fullmatch(r"[0-9a-f ]*", line.strip()):
                f[key] += line.replace(" ", "").strip()
            continue
        if key in ("Encryption", "Signature", "Ciphertext"):
            public = ints(f["Modulus"], f["Public exponent"])
            M, out = "x" + f["Message"], "x" + f[key]
            for private in (ints(f["Modulus"], f.get("Private exponent") or f["Exponent"]), ints(*(f[k] for k in (
                    "Prime 1", "Prime 2", "Prime exponent 1", "Prime exponent 2", "Coefficient")))):
                if "oaep" in base:
                    yield f"{masked('RSAES-OAEP-DECRYPT', h, mgf)} {out} {private} => {M}"
                elif "pss" in base:
                    yield f"{masked('RSASSA-PSS-SIGN', h, mgf)} 20 {M} x{f['Salt']} {private} => {out}"
                elif "crypt" in base:
                    yield f"RSAES-PKCS1-V1_5-DECRYPT {out} {private} => {M}"
                else:
                    yield f"{pkcs1('SIGN', h)} {M} {private} => {out}"
            if "oaep" in base and "Seed" in f:
                yield f"{masked('RSAES-OAEP-ENCRYPT', h, mgf)} {M} x{f['Seed']} {public} => {out}"
            elif "pss" in base:
                yield f"{masked('RSASSA-PSS-VERIFY', h, mgf)} 20 {M} {out} {public} => 1"
            elif "crypt" in base:
                yield f"RSAES-PKCS1-V1_5-ENCRYPT {M} x{f['Seed']} {public} => {out}"
            elif "sign" in base:
                yield f"{pkcs1('VERIFY', h)} {M} {out} {public} => 1"
        if key == "dbMask":
            yield f"MGF1-SHA-1 x{f.get('hash') or f['Seed']} {len(f[key]) // 2} => x{f[key]}"
        if key == "EM" and "pss" in base:
            yield f"EMSA-PSS-ENCODE-MGF1-SHA-1-SHA-1 20 x{f['Message']} 1023 x{f['Salt']} => x{f[key]}"
        key = m[1] if (m := re.fullmatch(r"# ([\w ]+?)( to be \w+| = .*|, the RSA.*)?:\s*", line)) else None
        key = {"seed": "Seed", "salt": "Salt"}.get(key, key)
        if key:
            f[key] = ""

def cavp(path):
    pss, text = "PSS" in path, open(path).read()
    sLen = pss and re.search(r"Salt len: (\d+)", text)[1]
    results, last = iter(re.findall(r"Result = (\w)", text)), None
    for r in rsp(path):
        if last == r.get("S"):  # a record that sets a key only
            continue
        last = r["S"]
        h, M, S, n = r["SHAAlg"], "x" + r["Msg"], "x" + r["S"].lower(), r["n"]
        good = next(results, "P") == "P"
        yield f"{masked('RSASSA-PSS-VERIFY', h, h)} {sLen} {M} {S} {ints(n, r['e'])} => {int(good)}" if pss else \
              f"{pkcs1('VERIFY', h)} {M} {S} {ints(n, r['e'])} => {int(good)}"
        if good and "d" in r:
            yield f"{masked('RSASSA-PSS-SIGN', h, h)} {sLen} {M} x{r['SaltVal']} {ints(n, r['d'])} => {S}" if pss else \
                  f"{pkcs1('SIGN', h)} {M} {ints(n, r['d'])} => {S}"

def acvp(path):
    for g in json.load(open(path))["testGroups"]:
        for t in (u for t in g["tests"] for u in t.get("resultsArray", [t])):
            good = t.get("testPassed", True)
            if "randomValue" in t:  # the randomized hashing of SP 800-106
                continue
            if g.get("sigType") == "pss":
                mgf = g["hashAlg"] if g.get("maskFunction", "mgf1") == "mgf1" else g["maskFunction"]
                op = masked("RSASSA-PSS-VERIFY", g["hashAlg"], mgf)
                if g.get("maskFunction") == "mgf1" and "SHAKE" in mgf:
                    op = op.replace("VERIFY-", "VERIFY-MGF1-")
                yield f"{op} {g['saltLen']} x{t['message']} x{t['signature']} {ints(g['n'], g['e'])} => {int(good)}"
                if good and "salt" in t:
                    EM = pow(*(int(x, 16) for x in (t["signature"], g["e"], g["n"]))).to_bytes(g["modulo"] // 8, "big")
                    yield f"{op.replace('RSASSA-PSS-VERIFY', 'EMSA-PSS-ENCODE')} {g['saltLen']} x{t['message']} " \
                          f"{g['modulo'] - 1} x{t['salt']} => x{EM.hex()}"
            elif g.get("sigType") == "pkcs1v1.5":
                yield f"{pkcs1('VERIFY', g['hashAlg'])} x{t['message']} x{t['signature']} {ints(g['n'], g['e'])} => {int(good)}"
            elif "ktsConfiguration" in g:
                side = "iut" if t.get("iutD") else "server"
                h, C = g["ktsConfiguration"]["hashAlg"], t.get("iutC") or t["serverC"]
                if not g["ktsConfiguration"]["associatedDataPattern"]:
                    yield f"{masked('RSAES-OAEP-DECRYPT', h, h)} x{C} {ints(t[side + 'N'], t[side + 'D'])} => x{t['dkm']}"
            elif "sigType" not in g:
                a, b, private, public = ("message", "signature", "RSASP1", "RSAVP1") if "message" in t else \
                    ("ct", "pt", "RSADP", "RSAEP") if "ct" in t else ("cipherText", "plainText", "RSADP", "RSAEP")
                x, n = int(t[a], 16), int(t["n"], 16)
                # SP 800-56B and FIPS 186-5 also refuse 0, 1 and n - 1, which RFC 8017 takes.
                if not good and x < n:
                    assert x in (0, 1, n - 1)
                    yield f"{public} {x} {n} {ints(t['e'])} => {x}"
                if good:
                    yield f"{public} {ints(t[b], t['n'], t['e'])} => {x}"
                if "p" in t:
                    key = ints(t["n"], t["d"]) if t["d"] else ints(*(t[k] for k in ("p", "q", "dmp1", "dmq1", "iqmp")))
                    yield f"{private} {x} {key} => {ints(t[b]) if good else x if x < n else 'fail'}"

def wycheproof(path):
    for g in json.load(open(path))["testGroups"]:
        kind, K = g["type"], g.get("privateKey") or g["publicKey"]
        public, keys = ints(K["modulus"], K["publicExponent"]), []
        if "privateKey" in g:
            keys = [ints(K["modulus"], K["privateExponent"])]
        if "prime1" in K:
            others = [x for t in K.get("otherPrimeInfos", []) for x in t]
            keys.append(ints(*(K[k] for k in ("prime1", "prime2", "exponent1", "exponent2", "coefficient")), *others))
            der = parts(parts(bytes.fromhex(g["privateKeyPkcs8"]))[2])
            yield f"RSAPrivateKey x{der.hex()} => {int(bool(others))} {public} {keys[0]} {keys[1]}"
        if der := g.get("publicKeyAsn") or g.get("keyAsn"):
            yield f"RSAPublicKey x{der} => {public}"
            yield f"RSAPublicKey {public} => x{der}"
            algorithm = parts(bytes.fromhex(g.get("publicKeyDer") or g["keyDer"]))[0]
            yield f"PKCS1Algorithms x{algorithm.hex()} => 1"
        if kind == "RsassaPssWithParametersVerify":
            yield f"RSASSA-PSS-params x{parts(algorithm)[1].hex()} => {options(g['sha'], g['mgfSha'])} {g['sLen']}"
        for t in g["tests"]:
            # Of the cases left open, RFC 8017 refuses only a DigestInfo without NULL.
            good = t["result"] != "invalid" and "MissingNull" not in t["flags"]
            M = "x" + t["msg"]
            if kind == "RsaesOaepDecrypt":
                for key in keys:
                    yield f"{masked('RSAES-OAEP-DECRYPT', g['sha'], g['mgfSha'])} x{t['ct']} x{t['label']} {key} => {M if good else 'fail'}"
            elif kind == "RsaesPkcs1Decrypt":
                for key in keys:
                    yield f"RSAES-PKCS1-V1_5-DECRYPT x{t['ct']} {key} => {M if good else 'fail'}"
            elif kind == "RsassaPkcs1Generate":
                yield f"{pkcs1('SIGN', g['sha'])} {M} {keys[0]} => x{t['sig']}"
            elif kind == "RsassaPkcs1Verify":
                yield f"{pkcs1('VERIFY', g['sha'])} {M} x{t['sig']} {public} => {int(good)}"
            else:
                op = masked("RSASSA-PSS-VERIFY", g["sha"], g["mgfSha"] or g["mgf"])
                yield f"{op} {g['sLen']} {M} x{t['sig']} {public} => {int(good)}"

def boringssl(path, start=""):
    """The records of a file of BoringSSL or Botan, from the first line that begins with start. Quoted values become
    hexadecimal."""
    text = "\n" + open(path).read()
    for part in re.sub(r"(?m)^#.*\n| +#.*", "", text[text.index("\n" + start):] + "\n").split("\n\n"):
        if r := dict(re.findall(r"(?m)^(\w+)(?: += ?(.*))?$", part)):
            yield {k: v[1:-1].encode().hex() if v[:1] == '"' else v for k, v in r.items()}

# Refusals that concern the library's interface or its choice of algorithms.
INTERFACE = {"VALUE_MISSING", "INVALID_MESSAGE_LENGTH", "INVALID_PSS_SALTLEN", "INVALID_DIGEST_TYPE", "INVALID_MGF1_MD",
             "ILLEGAL_OR_UNSUPPORTED_PADDING_MODE", "OPERATION_NOT_SUPPORTED_FOR_THIS_KEYTYPE", "NO_DEFAULT_DIGEST",
             "INVALID_PADDING_MODE", "DATA_TOO_SMALL"}

def boringssl_rsa(path):
    """Signatures are on a hash value. Round trips, and salt lengths that the library finds, are left out."""
    keys, number = {}, lambda x: str(int.from_bytes(parts(x), "big"))
    for r in boringssl(path):
        good = "Error" not in r
        if "Key" in r:
            if r["Key"].endswith("Negative"):
                yield f"RSAPublicKey x{parts(parts(bytes.fromhex(r['SPKI']))[1])[1:].hex()} => fail"
            if r["Key"].endswith(("Invalid", "TrailerField")) or good:
                yield f"PKCS1Algorithms x{parts(bytes.fromhex(r['SPKI']))[0].hex()} => {int(good)}"
            if good:
                public = " ".join(map(number, parts(bytes.fromhex(r["RSAPublicKey"]))))
                keys[r["Key"]] = [public]
                yield f"RSAPublicKey x{r['RSAPublicKey']} => {public}"
                yield f"RSAPublicKey {public} => x{r['RSAPublicKey']}"
            if good and "RSAPrivateKey" in r:
                _, n, e, d, *crt = map(number, parts(bytes.fromhex(r["RSAPrivateKey"])))
                keys[r["Key"] + "/Private"] = [f"{n} {d}", " ".join(crt)]
                yield f"RSAPrivateKey x{r['RSAPrivateKey']} => 0 {n} {e} {n} {d} {' '.join(crt)}"
            continue
        op, key = next(iter(r.items()))
        constrained = re.search(r"PSS-(SHA\d+)", key)
        padding, h = r.get("RSAPadding", "PSS" if constrained else "PKCS1"), r.get("Digest", constrained and constrained[1])
        if r.get("Error") in INTERFACE or not ("Output" in r or "Error" in r) or r.get("PSSSaltLength") == "-2":
            continue
        M, S, sign = "x" + r["Input"], "x" + r.get("Output", ""), op.startswith("Sign")
        tail = f"=> {S if good else 'fail'}" if sign or op == "Decrypt" else f"=> {int(good)}"
        for K in keys[key]:
            if op == "Decrypt" and padding == "OAEP":
                h = r.get("OAEPDigest", "SHA1")
                yield f"{masked('RSAES-OAEP-DECRYPT', h, r.get('MGF1Digest', h))} {M} x{r.get('OAEPLabel', '')} {K} {tail}"
            elif op == "Decrypt":
                yield f"RSAES-PKCS1-V1_5-DECRYPT {M} {K} {tail}"
            elif padding == "None":
                if good:
                    yield f"RSASP1 {ints(M[1:])} {K} => {ints(S[1:])}" if sign else f"RSAVP1 {ints(S[1:])} {K} => {ints(M[1:])}"
            elif padding == "PSS":
                sLen = int(r.get("PSSSaltLength", -1))
                sLen = len(M) // 2 if sLen < 0 else sLen
                op = masked("digest-PSS-" + ("SIGN" if sign else "VERIFY"), h, r.get("MGF1Digest", h))
                yield f"{op} {sLen} {M} {'x' + '00' * sLen if sign else S} {K} {tail}"
            elif h and op.endswith("Message"):
                yield f"{pkcs1('SIGN' if sign else 'VERIFY', h)} {M} {'' if sign else S + ' '}{K} {tail}"
            elif h:
                args = ["x"] + [S] * (not sign) + K.split()
                yield (f"{pkcs1('SIGN' if sign else 'VERIFY', h).removesuffix(name(h))}table 128 {len(M) // 2} 1000 "
                       f"{len(args)} {' '.join(args)} x {M} {tail}")

def boringssl_lcm(path):
    for r in boringssl(path):
        yield f"lambda {int(r['A'], 16) + 1} {int(r['B'], 16) + 1} => {ints(r['LCM'])}"

FORMATS = {"boringssl-rsa": boringssl_rsa, "boringssl-lcm": boringssl_lcm, "rsa-laboratories": laboratories, "cavp-rsa": cavp, "acvp-rsa": acvp, "wycheproof-rsa": wycheproof}
