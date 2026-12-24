import base64, os, re, zipfile

NIST = "60864801650304"
FAMILIES = {"mldsa": [f"{NIST}03{i:02x}" for i in range(17, 20)],
            "slhdsa": [f"{NIST}03{i:02x}" for i in [*range(20, 32), *range(35, 47)]],
            "mlkem": [f"{NIST}04{i:02x}" for i in range(1, 4)],
            "edwards": ["2b656e", "2b656f", "2b6570", "2b6571"], "ec": ["2a8648ce3d0201"]}

def parts(x):
    """The encodings inside a constructed encoding."""
    out, x = [], contents(x)
    while x:
        n = len(x) - len(contents(x, rest=True))
        out, x = out + [x[:n]], x[n:]
    return out

def contents(x, rest=False):
    k = x[1] % 128 * (x[1] > 127)
    n = int.from_bytes(x[2:2 + k], "big") if k else x[1]
    return x[2 + k + n:] if rest else x[2 + k:2 + k + n]

class Certificate:
    def __init__(self, x):
        tbs = parts(parts(x)[0])
        self.der, self.issuer, self.subject, self.key = x, tbs[3], tbs[5], tbs[6]
        self.signature, self.oid = parts(parts(x)[1])[0], parts(parts(self.key)[0])[0]
        self.raw = contents(parts(self.key)[1])[1:]
        extensions = {contents(e[0]).hex(): contents(e[-1]) for t in tbs[7:] if t[0] == 0xa3
                      for e in map(parts, parts(parts(t)[0]))}
        self.usage, self.identifier = extensions.get("551d0f"), extensions.get("551d0e")
        self.cA = int(b"\x01\x01\xff" in parts(extensions.get("551d13", b"\x30\x00")))

    def allowed(self, family, verdict):
        """The line for the extension. RFC 8410 is taken with RFC 9295, and RFC 5480 with RFC 8813."""
        a = FAMILIES[family].index(contents(self.oid).hex())
        op = {"mlkem": "usage", "edwards": f"usage-9295 {a} {self.cA} 0", "ec": f"usage-8813 0 {self.cA}"}
        if self.usage:
            yield f"{op.get(family, f'usage {self.cA}')} x{self.usage.hex()} => {verdict}"

    def public(self):
        return f"public x{self.key.hex()} => x{self.oid.hex()} x{self.raw.hex()} 1"

    def verify(self, x, family, verdict):
        return f"verify x{self.key.hex()} x{x.hex()} =>" + f" {verdict}" * (1 + (family == "edwards"))

def private(x):
    K = parts(x)
    more = {p[0]: p for p in K[3:]}
    attributes = "x31" + more[0xa0][1:].hex() if 0xa0 in more else 0
    public = "x" + contents(more[0x81])[1:].hex() if 0x81 in more else 0
    return f"private x{x.hex()} => x{parts(K[1])[0].hex()} {len(contents(K[2]))} {attributes} {public} 1"

def pem(text):
    return base64.b64decode(re.search(r"-----BEGIN [^-]*-----(.*?)-----END", text, re.S)[1])

# Files and extensions that are left out, as arcs under 2.16.840.1.101.3.4 and kinds.
LEFT_OUT = {"botan": r"3\.1[789]_seed_priv", "carl-redhound": r"3\.(3[5-9]|4\d)_ta", "leancrypto": "usage",
            "seventhsense.ai": r"4.*|3\.1[789]_\w+_priv|.*_both_priv"}

def hackathon(family):
    def lines(path):
        archive, files, provider = zipfile.ZipFile(path), {}, os.path.basename(path)[:-4]
        for name in archive.namelist():
            m = re.fullmatch(r"(?!__|.*external_)(.*/)?\w[\w-]*-2\.16\.840\.1\.101\.3\.4\.([34])\.(\d+)_(\w+)\.(der|bin|pem)", name)
            if m and not re.fullmatch(LEFT_OUT.get(provider, ""), f"{m[2]}.{m[3]}_{m[4]}"):
                x = archive.read(name)
                files[f"{NIST}{int(m[2]):02x}{int(m[3]):02x}", m[4]] = pem(x.decode()) if m[5] == "pem" else x
        for oid in FAMILIES[family]:
            if not (x := files.get((oid, "ee" if family == "mlkem" else "ta"))):
                continue
            C = Certificate(x)
            yield C.public()
            if LEFT_OUT.get(provider) != "usage":
                yield from C.allowed(family, 1)
            if (y := files.get((contents(C.signature).hex(), "ta"))) and Certificate(y).subject == C.issuer:
                yield Certificate(y).verify(x, family, 1)
            for kind in "seed_priv", "seed", "expandedkey_priv", "both_priv", "priv":
                if not (K := files.get((oid, kind))):
                    continue
                yield private(K)
                yield f"consistent x{K.hex()} => 1"
                if family == "slhdsa":
                    n, SK = len(C.raw) // 2, contents(parts(K)[2])
                    yield f"elements x{K.hex()} => " + " ".join("x" + y.hex() for y in (SK[:n], SK[n:2 * n], C.raw[:n], C.raw[n:]))
                    continue
                yield f"key-pair x{K.hex()} => {'1 ' * (family == 'mldsa')}x{C.key.hex()}"
                if (oid, "ciphertext") in files and (oid, "ss") in files:
                    yield f"decapsulate x{K.hex()} x{files[oid, 'ciphertext'].hex()} => x{files[oid, 'ss'].hex()}"
    return lines

def pkits(family):
    """Certificates and revocation lists under the key that their authority key identifier names."""
    def lines(path):
        archive = zipfile.ZipFile(path)
        files = {n: archive.read(n) for n in archive.namelist() if re.search(r"\.(der|crl)$", n)}
        keys = {contents(C.identifier): C for n, x in files.items() if n[-1] == "r" and (C := Certificate(x)).identifier}
        for name, x in files.items():
            if m := re.search(rb"\x06\x03\x55\x1d\x23\x04.\x30.\x80\x14(.{20})", parts(x)[0], re.S):
                bad = re.search("BadSignedCACert|InvalidEESignatureTest3EE|BadCRLSignatureCACRL", name)
                yield keys[m[1]].verify(x, family, int(not bad))
    return lines

def pkilint(family):
    """The findings follow the certificate."""
    def lines(path):
        text = open(path).read()
        C = Certificate(pem(text))
        if contents(C.oid).hex() not in FAMILIES[family]:
            return
        yield from C.allowed(family, int(not re.search("pkix.key_usage_value|pkix.ee_certificate_keycertsign", text)))
        if family == "ec":
            return
        if re.search(r"subjectPublicKeyInfo,\w+,FATAL", text):
            yield f"public x{C.key.hex()} => fail"
            return
        yield C.public()
        if C.issuer == C.subject and C.signature == C.oid and "ERROR" not in text:
            yield C.verify(C.der, family, 1)
    return lines

def zlint(family):
    """The name of a file gives the verdict. Parameters inside what is signed are beyond the operations."""
    def lines(path):
        x, name = pem(open(path).read()), os.path.basename(path)
        if family == "mldsa" and "mldsa" in name.lower() and "TBS" not in name:
            yield Certificate(pem(open(os.path.dirname(path) + "/mldsa65CA.pem").read())).verify(x, family, int("Null" not in name))
        if not name.startswith("crl") and contents((C := Certificate(x)).oid).hex() in FAMILIES[family]:
            yield from C.allowed(family, int("InvalidKU" not in name))
    return lines

def evp(family):
    """The keys in the files of BoringSSL for its interface EVP, and the operations on them that the documents define."""
    def lines(path):
        keys = {}
        for block in re.split(r"\n\s*\n", open(path).read()):
            t = dict(re.findall(r"^(\w+)(?: = (.*))?$", block, re.M))
            keys[t.get("Key")] = t
            P, K, refused = t.get("SPKI"), t.get("PKCS8"), t.get("Error") == "DECODE_ERROR"
            if P:
                yield f"public x{P} => " + ("fail" if refused else f"x{parts(parts(bytes.fromhex(P))[0])[0].hex()} x{t['RawPublic']} 1")
            if K:
                yield f"private x{K} => fail" if refused else private(bytes.fromhex(K))
            if P and K and family != "slhdsa":
                yield f"key-pair x{K} => {'1 ' * (family == 'mldsa')}x{P}{' 1' * (family == 'edwards')}"
            elif P and K:
                yield f"consistent x{K} => 1"
            own = keys.get((t.get("Decapsulate") or t.get("Derive") or "/").split("/")[0], {}).get("PKCS8")
            if "Decapsulate" in t and own:
                yield f"decapsulate x{own} x{t['Input']} => " + ("fail" if "DecapsulateFail" in t else "x" + t["Output"])
            if "Derive" in t and "Output" in t:
                yield f"shared x{own} x{keys[t['DerivePeer']]['SPKI']} => x{t['Output']}"
    return lines

distinct = lambda lines: lambda path: dict.fromkeys(lines(path))
FORMATS = {f"{source.__name__}-{family}": distinct(source(family))
           for source in (hackathon, pkits, pkilint, zlint, evp) for family in FAMILIES}
