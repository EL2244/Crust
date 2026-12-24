import re
from Rfc5297 import aead, botan, records, rooterberg, tests

def boringssl(path):
    """A value in quotation marks is text."""
    value = lambda v: v[1:-1].encode().hex() if v.startswith('"') else v
    for text in re.split(r"^(?=KEY:)", open(path).read(), flags=re.M)[1:]:
        r = {k: value(v.strip()) for k, v in re.findall(r"^(\w+):(.*)", text, re.M)}
        yield from aead(IDS[len(r["KEY"])], r["KEY"], r["NONCE"], r["IN"], r["AD"], r["CT"] + r["TAG"])

IDS = {32: 30, 64: 31}
FORMATS = {
    "rooterberg-gcm-siv": lambda p: (l for t in rooterberg(p) for l in aead(
        IDS[len(t["key"])], t["key"], t["iv"], t["msg"], t["aad"], t["ct"] + t["tag"], t["valid"])),
    "boringssl-gcm-siv": boringssl,
    "botan-gcm-siv": lambda p: (l for _, r in botan(p) for l in aead(
        IDS[len(r["Key"])], r["Key"], r["Nonce"], r["In"], r.get("AD", ""), r["Out"])),
    "openssl-gcm-siv": lambda p: (l for r in records(p) for l in aead(
        IDS[len(r["Key"])], r["Key"], r["IV"], r["Plaintext"], r.get("AAD", ""), r["Ciphertext"] + r["Tag"])),
    "wycheproof-gcm-siv": lambda p: (l for t in tests(p) for l in aead(
        IDS[len(t["key"])], t["key"], t["iv"], t["msg"], t["aad"], t["ct"] + t["tag"], t["result"] == "valid")),
    "acvp-gcm-siv": lambda p: (l for t in tests(p) for l in aead(
        IDS[len(t["key"])], t["key"], t["iv"], t.get("pt"), t["aad"], t["ct"], t.get("testPassed", True)))}
