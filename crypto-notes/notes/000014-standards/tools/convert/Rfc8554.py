import json, re
from Rfc8391 import records

def typecode(key, at):
    return int(key[2 * at:2 * at + 8], 16)

def acvp_lms(path):
    """Key generation, and the verdicts on signatures. The files on signing give no private keys."""
    for g in json.load(open(path))["testGroups"]:
        for t in g["tests"]:
            key = t.get("publicKey") or g["publicKey"]
            if "seed" in t:
                yield f"LMS.keyPair {typecode(key, 0)} {typecode(key, 4)} x{t['seed']} x{t['i']} => x{key} 0"
            else:
                yield f"LMS.verify x{key} x{t['signature']} x{t['message']} => {int(t.get('testPassed', True))}"

P = {1: 265, 2: 133, 3: 67, 4: 34}

def hss(path):
    """The verdicts in the files of Botan and liboqs. Two files of liboqs have an LMS key and signature without the
    number of levels. A private key of Botan gives the key pair of the top level and its signature on the next key."""
    for r in records(path):
        S, M = r.get("Signature", r.get("InvalidSignature", r.get("sm"))), r.get("Msg", r.get("msg"))
        if key := r.get("PrivateKey"):
            lms, ots = typecode(key, 12), typecode(key, 16)
            top, end = f"{lms} {ots} x{key[-96:-32]} x{key[-32:]}", 8 + 2 * (44 + 32 * (P[ots] + 5 * (lms - 4)))
            yield f"HSS.top {top} {typecode(key, 0)} x{S} x{M} => 1"
            yield f"LMS.sign {top} {typecode(S, 4)} x{S[end:end + 112]} x{S[24:88]} => x{S[8:end]} {typecode(S, 4) + 1}"
            continue
        key = r.get("PublicKey", r.get("pk"))
        op = "LMS" if len(key) == 112 and "pk" in r else "HSS"
        yield f"{op}.verify x{key} x{S} x{M} => {int('InvalidSignature' not in r)}"

def botan_keys(path):
    """Public keys from SEED and I by Appendix A."""
    for r in records(path):
        if "TypeId" in r:
            yield f"LMOTS.pseudorandom 5 {r['TypeId']} x{r['Seed']} x{r['I']} {r['q']} => x{r['PublicKey']}"
        else:
            key = r["PublicKey"]
            yield f"LMS.keyPair {typecode(key, 0)} {typecode(key, 4)} x{r['Seed']} x{key[16:48]} => x{key} 0"

def mbedtls(path):
    for op, M, S, key, result in re.findall(r'^(lms|lmots)_verify_test:"(\w*)":"(\w*)":"(\w*)":(\w+)', open(path).read(), re.M):
        yield f"{op.upper()}.verify x{key} x{S} x{M} => {int(result == '0')}"

FORMATS = {"acvp-lms": acvp_lms, "hss": hss, "botan-lms-keys": botan_keys, "mbedtls-lms": mbedtls}
