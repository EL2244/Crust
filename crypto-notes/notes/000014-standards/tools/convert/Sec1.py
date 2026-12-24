import functools, json, re
from Rfc8017 import boringssl
from Sp800186 import NAMES, n, records

HASHES = ["SHA-1", "SHA-224", "SHA-256", "SHA-384", "SHA-512", "SHA-512/224", "SHA-512/256",
          "SHA3-224", "SHA3-256", "SHA3-384", "SHA3-512", "SHAKE128", "SHAKE256"]
H = lambda name: HASHES.index(name.replace("SHA2", "SHA").replace("SHAKE-", "SHAKE"))
groups = lambda path: json.load(open(path))["testGroups"]

def cavp_ecdsa(path):
    for curve, sha, r in records(path):
        sha = sha or "SHA-1"
        if "k" in r:
            yield f"sign-{curve} {H(sha)} {n(r['d'])} x{r['Msg']} 0 {n(r['k'])} => {n(r['R'])} {n(r['S'])}"
        else:
            yield (f"verify-key-{curve} {H(sha)} {n(r['Qx'])} {n(r['Qy'])} x{r['Msg']} {n(r['R'])} {n(r['S'])} => "
                   f"{int(r.get('Result', 'P') == 'P')}")

def acvp_ecdsa(path):
    """Groups with the randomized hashing of SP 800-106 are left out."""
    for g in groups(path):
        for t in g["tests"] * ("conformance" not in g):
            head, tail = f"{g['curve']} {H(g['hashAlg'])}", f"{n(t['r'])} {n(t['s'])}"
            if "k" in t:
                yield f"sign-{head} {n(g['d'])} x{t['message']} 0 {n(t['k'])} => {tail}"
            else:
                yield f"verify-key-{head} {n(t['qx'])} {n(t['qy'])} x{t['message']} {tail} => {int(t['testPassed'])}"

def acvp_agreement(path):
    """The shared secrets of the cases that pass, in the schemes that use one primitive."""
    for g in groups(path):
        curve, scheme = g.get("curve") or g["domainParameterGenerationMode"], g.get("scheme", "")
        for t in (t for t in g["tests"] if t["testPassed"] and "z" in t):
            point = lambda k: f"{n(t[k + 'X'])} {n(t[k + 'Y'])}"
            if scheme == "fullMqv":
                yield (f"mqv-{curve} {n(t['staticPrivateIut'])} {n(t['ephemeralPrivateIut'])} "
                       f"{point('staticPublicServer')} {point('ephemeralPublicServer')} => x{t['z']}")
            elif scheme in ("staticUnified", "ephemeralUnified"):
                k = scheme[:-7]
                yield f"cdh-{curve} {n(t[k + 'PrivateIut'])} {point(k + 'PublicServer')} => x{t['z']}"
            elif not scheme:
                yield f"cdh-{curve} {n(t['privateIut'])} {point('publicServer')} => x{t['z']}"

def acvp_x963(path):
    for g in groups(path):
        for t in g["tests"]:
            yield f"kdf {H(g['hashAlg'])} x{t['z']} {g['keyDataLength'] // 8} x{t['sharedInfo']} => x{t['keyData']}"

def cavp_x963(path):
    for part in re.split(r"\[(?=SHA)", open(path).read())[1:]:
        for z, info, key in re.findall(r"Z = (\w+)\nSharedInfo = (\w*)\n.*?key_data = (\w+)", part, re.S):
            yield f"kdf {H(part[:part.index(']')])} x{z} {len(key) // 2} x{info} => x{key}"

@functools.cache
def explicit():
    """The parameters of the curves over prime fields that Wycheproof lists, as arguments."""
    return {t["name"]: " " + " ".join(str(n(t[k])) for k in ("p", "a", "b", "gx", "gy", "n")) + f" {t['h']}"
            for g in groups("../Sp800186/wycheproof/ec_prime_order_curves_test.json") for t in g["tests"]}

curve = lambda name: "-" + NAMES[name] if name in NAMES else explicit()[name]

def wycheproof_ecdsa(path):
    """Cases on the length of a signature in the form of IEEE 1363 are left out."""
    for g in groups(path):
        key = g["publicKey"]
        head = f"{curve(key['curve'])} {H(g['sha'])} {n(key['wx'])} {n(key['wy'])}"
        for t in g["tests"]:
            valid, sig = int(t["result"] == "valid"), t["sig"]
            if g["type"] == "EcdsaVerify":
                yield f"verify-der{head} x{t['msg']} x{sig} => {valid}"
            elif len(sig) % 4 == 0 and sig and "SignatureSize" not in t["flags"]:
                yield f"verify{head} x{t['msg']} {n(sig[:len(sig) // 2])} {n(sig[len(sig) // 2:])} => {valid}"

OIDS = {"secp224r1": "2b81040021", "secp256r1": "2a8648ce3d030107", "secp384r1": "2b81040022", "secp521r1": "2b81040023",
        "secp256k1": "2b8104000a", "sect283k1": "2b81040010", "sect283r1": "2b81040011", "sect409k1": "2b81040024",
        "sect409r1": "2b81040025", "sect571k1": "2b81040026", "sect571r1": "2b81040027",
        **{f"brainpoolP{b}r1": f"2b240303020801010{i:x}" for b, i in ((224, 5), (256, 7), (320, 9), (384, 11), (512, 13))}}

def wycheproof_ecdh(path):
    """Of the acceptable cases, only those with a compressed point are taken."""
    for g in groups(path):
        op, oid = ("dh-der", f" x06{len(OIDS[g['curve']]) // 2:02x}{OIDS[g['curve']]}") if g["encoding"] == "asn" else ("dh-encoded", "")
        for t in g["tests"]:
            if t["result"] != "acceptable" or "CompressedPublic" in t["flags"]:
                yield (f"{op}{curve(g['curve'])} {n(t['private'])} x{t['public']}{oid} => "
                       + ("fail" if t["result"] == "invalid" else "x" + t["shared"]))

def boringssl_keys(path):
    """Points in both forms, key pairs and shared secrets. The library takes each form in its own field only."""
    for r in boringssl(path):
        if "PeerX" in r:
            yield f"cdh-{r['Curve']} {n(r['Private'])} {n(r['PeerX'])} {n(r['PeerY'])} => x{r['Z']}"
            continue
        curve, long, short = r.get("Algorithm", "")[3:], r.get("ECUncompressedPoint"), r.get("ECCompressedPoint")
        if "Error" in r and (long or short) and "WrongForm" not in r["Key"]:
            yield f"dh-encoded-{curve} 1 x{long or short} => fail"
        elif long and short:
            half = len(long) // 2 - 1
            xy = f"{n(long[2:2 + half])} {n(long[2 + half:])}"
            yield f"encode-{curve} {xy} => x{short} x{long}"
            yield from (f"decode-{curve} x{x} => 1 {xy}" for x in (long, short))
            if d := r.get("ECPrivateScalar"):
                yield f"keypair-{curve} {n(d)} => {n(d)} {xy}"

def botan_recovery(path):
    for r in boringssl(path, ""):
        Q = r["Pubkey"]
        xy = f"{n(Q[2:66])} {n(Q[66:])}"
        yield f"recover-digest-{NAMES[r['Group']]} x{r['Msg']} {n(r['R'])} {n(r['S'])} {xy} => 1 {xy} {int(r['V'] == '0')}"

FORMATS = {"botan-recovery": botan_recovery, "boringssl-ec-keys": lambda path: dict.fromkeys(boringssl_keys(path)), "cavp-ecdsa": cavp_ecdsa, "acvp-ecdsa": acvp_ecdsa, "acvp-ec-agreement": acvp_agreement,
           "acvp-x963": acvp_x963, "cavp-x963": cavp_x963, "wycheproof-ecdsa": wycheproof_ecdsa,
           "wycheproof-ecdh": wycheproof_ecdh}
