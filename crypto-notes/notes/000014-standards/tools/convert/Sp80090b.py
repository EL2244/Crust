"""Vectors for the conditioning components, the initial estimate and the health tests, and the vetted functions on bytes."""
import hashlib, hmac, json, re
from fractions import Fraction
from Sp80090a import Ctr, Hash

HASHES = ["sha1", "sha224", "sha256", "sha384", "sha512", "sha512_224", "sha512_256",
          "sha3_224", "sha3_256", "sha3_384", "sha3_512"]  # as in Run/Sp80090a.lean
ACVP = ["SHA-1", "SHA2-224", "SHA2-256", "SHA2-384", "SHA2-512", "SHA2-512/224", "SHA2-512/256"]

def vetted(c, p, key, s):
    """Function c of 3.1.5.1.1, with hash function p or keys of p bits."""
    from cryptography.hazmat.primitives import cmac
    from cryptography.hazmat.primitives.ciphers import Cipher, algorithms, modes
    if c == 2:
        m = cmac.CMAC(algorithms.AES(key))
        m.update(s)
        return m.finalize()
    if c == 3:
        return (bytes(16) + Cipher(algorithms.AES(key), modes.CBC(bytes(16))).encryptor().update(s))[-16:]
    if c == 6:
        return Ctr(p, 128, True).df(s, p // 8)
    H = hashlib.new(HASHES[p], s)
    return hmac.digest(key, s, HASHES[p]) if c == 1 else H.digest() if c == 4 else Hash(HASHES[p]).df(s, H.digest_size)

def cases(path):
    for g in json.load(open(path))["testGroups"]:
        for t in g["tests"]:
            out, k = t.get("ct", t.get("requestedBits")).lower(), g.get("keyLen")
            n = 4 * len(out)
            if "ct" in t:
                line = f"vetted 3 {k} x{t['key']} x{t['pt']} => 128 128"
            elif k:
                line = f"{f'vetted 6 {k} x' if k == n else f'returning {k} {n}'} x{t['inputString']} => {k} {n}"
            else:
                s = format(int("1" + t["payload"], 16), "b")[1:1 + t["payloadLen"]]
                line = f"vetted 5 {ACVP.index(g['hashAlg'])} x b{s} => {n} {n}"
            yield g["tgId"], f"{line} x{out}"

def initial(path):
    """The tool has no estimate of the submitter, and bounds its result by the width of a sample."""
    text = open(path).read()
    n = int(re.search(r"(\d)-bit-wide", text)[1])
    value = lambda name: Fraction((re.findall(rf"^{name}\W+([\d.]+)", text, re.M) or ["0"])[0])
    args = " ".join(f"{v.numerator} {v.denominator}" for v in (value("H_original"), value("H_bitstring")))
    yield f"H_I {int(n == 1)} {n} {args} {n} 1 => {round(value('Assessed min entropy') * 10**9)}"

def replay(path):
    """The samples are the differences of the time stamps, the first one from 0, and for the repetition count test the
    differences of these. The cutoffs are the library's, which does not count the first sample of a run."""
    differences = lambda x: [b - a for a, b in zip([0] + x, x)]
    first = differences([int(l) for l in open(path) if l[0].isdigit()])
    for C, names in (459, "apt-"), (479, "apt-permanent"):
        yield f"APT-signals {C} 512 {' '.join(map(str, first))} => b{int(names in path)}"
    for C, names in ((91, "rct-"), (181, "rct-permanent")) * ("apt-" not in path):
        yield f"RCT-signals {C} {' '.join(map(str, differences(first)))} => b{int(names in path)}"

FORMATS = {"nist-initial": initial, "jitterentropy-replay": replay,
           "acvp-conditioning": lambda p: [line for _, line in cases(p)],
           "acvp-conditioning-first": lambda p: dict(sorted(cases(p), key=lambda c: -len(c[1]))).values()}
