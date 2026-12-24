import re
from Rfc5297 import botan, rooterberg
from Sp80038b import rfc

def cavp(path):
    for text in open(path).read().split("Count")[1:]:
        r = dict(re.findall(r"^(\w+) = (\w*)", text, re.M))
        yield from rfc("x" + r["Key"], 8 * int(r["Tlen"]), r["Msg"][:2 * int(r["Mlen"])], r["Mac"], r["Result"] == "P")

def libtomcrypt(path):
    """Key and message count up from zero, and each later key is the MAC before it."""
    key = bytes(range(16)).hex()
    for n, tag in re.findall(r"^ *(\d+): (\w+)", open(path).read().lower(), re.M):
        yield from rfc("x" + key, 128, bytes(range(int(n))).hex(), tag, True)
        key = tag

FORMATS = {"cavp-rfc4493": cavp, "libtomcrypt-rfc4493": libtomcrypt,
           "rooterberg-rfc4493": lambda p: (l for t in rooterberg(p) for l in rfc(
               "x" + t["key"], 4 * len(t["mac"]), t["msg"], t["mac"], True)),
           "botan-rfc4493": lambda p: (l for title, r in botan(p) if title == "CMAC(AES-128)" for l in rfc(
               "x" + r["Key"], 4 * len(r["Out"]), r["In"], r["Out"], True))}
