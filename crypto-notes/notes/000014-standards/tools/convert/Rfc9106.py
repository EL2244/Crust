import os, re
from common import botan, evp

def pyca_argon2(path, large):
    y = ["argon2d.txt", "argon2i.txt", "argon2id.txt"].index(os.path.basename(path))
    for record in open(path).read().split("COUNT")[1:]:
        r = dict(map(str.strip, l.split("=")) for l in record.splitlines()[1:] if "=" in l and l[0] != "#")
        if (int(r["memcost"]) > 1024) == large:
            yield (f"Argon2 x{r['pass']} x{r['salt']} {r['lanes']} {r['length']} {r['memcost']} {r['iter']} x13 "
                   f"x{r.get('secret', '')} x{r.get('ad', '')} {y} => x{r['output']}")

TYPES = ["argon2d", "argon2i", "argon2id"]

def phc_argon2(path):
    """The digest H0, all blocks after each pass, and the tag."""
    text = open(path).read()
    field = lambda name: re.search(name + r"\S*: (.*)", text)[1].replace(" ", "")
    m, t, p, T = re.findall(r"\d+", re.search("Memory.*", text)[0])
    inputs = (f"x{field('Password')} x{field('Salt')} {p} {T} {m} {t} x13 x{field('Secret')} x{field('Associated data')} "
              f"{TYPES.index(text.split()[1].lower())}")
    yield f"H0 {inputs} => x{field('Pre-hashing digest')}"
    for r, blocks in enumerate(text.split("After pass")[1:]):
        words = re.findall(r"\]: (\w+)", blocks)
        for k in range(int(m)):
            block = "".join(bytes.fromhex(w)[::-1].hex() for w in words[128 * k:128 * k + 128])
            yield f"block {inputs} {r} {k * int(p) // int(m)} {k % (int(m) // int(p))} => x{block}"
    yield f"Argon2 {inputs} => x{field('Tag')}"

def botan_argon2(path, large):
    """Without the cases of more than 200 lanes times passes, which take minutes each."""
    for name, r in botan(path):
        if (int(r["M"]) * int(r["T"]) > 2000) == large and int(r["P"]) * int(r["T"]) <= 200:
            yield (f"Argon2 x{r['Passphrase']} x{r['Salt']} {r['P']} {len(r['Output']) // 2} {r['M']} {r['T']} x13 "
                   f"x{r.get('Secret', '')} x{r.get('AD', '')} {TYPES.index(name.lower())} => x{r['Output']}")

def openssl_refusals(path):
    """One input out of range, and the others as in 5.1. The RFC has no threads and no shortest salt."""
    for r in evp(path):
        if "Result" in r and not {"threads", "hexsalt"} & set(r):
            p, T, t, v = (int(r.get(k, d), 0) for k, d in (("lanes", "4"), ("size", "32"), ("iter", "3"), ("version", "19")))
            yield f"inputs x{'01' * 32} x{'02' * 16} {p} {T} {max(32, 8 * p)} {t} x{v:02x} x x {TYPES.index(r['KDF'].lower())} => fail"

FORMATS = {"phc-argon2": phc_argon2, "openssl-argon2-refusals": openssl_refusals,
           "botan-argon2": lambda path: botan_argon2(path, False), "botan-argon2-large": lambda path: botan_argon2(path, True),
           "pyca-argon2": lambda path: pyca_argon2(path, False), "pyca-argon2-large": lambda path: pyca_argon2(path, True)}
