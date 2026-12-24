import json
from common import botan

def botan_scrypt(path, keep):
    for _, r in botan(path):
        if keep(int(r["N"]) * int(r["R"]) * int(r["P"])):
            yield (f"scrypt x{r['Passphrase'].encode().hex()} x{r['Salt']} {r['N']} {r['R']} {r['P']} "
                   f"{len(r['Output']) // 2} => x{r['Output']}")

def scrypt_js(path):
    """The first four cases are those of section 12, and the last has both the long password and the long salt."""
    for t in json.load(open(path))[4::3]:
        yield f"scrypt x{t['password']} x{t['salt']} {t['N']} {t['r']} {t['p']} {t['dkLen']} => x{t['derivedKey']}"

def rooterberg_scrypt(path):
    for t in json.load(open(path))["tests"]:
        yield (f"scrypt x{t['password']} x{t['salt']} {t['n']} {t['r']} {t['p']} {t['dkLen']} => "
               + ("x" + t["dk"] if t["valid"] else "fail"))

def element(x):
    """The length of the identifier and length octets, and of the whole, if the length octets are DER."""
    k = x[1] - 128 if len(x) > 1 and x[1] > 128 else 0
    n = int.from_bytes(x[2:2 + k]) if k else x[1] if len(x) > 1 else 128
    return (2 + k, 2 + k + n) if (n > 127) == (k > 0) and k == (n.bit_length() + 7) // 8 * (k > 0) else (0, -1)

def rooterberg_pkcs8(path):
    """The cases whose outer sequence and octet string are intact, and whose verdict does not rest on the key inside."""
    for t in json.load(open(path))["tests"]:
        x = bytes.fromhex(t["ct"])
        start, end = element(x)
        a = x[start:start + element(x[start:])[1]]
        C = x[start + len(a):]
        if x[:1] == b"0" and end == len(x) and C[:1] == b"\4" and element(C)[1] == len(C) and "ModifiedPlaintext" not in t["flags"]:
            yield (f"PBES2-Decryption x{a.hex()} x{t['password']} x{C[element(C)[0]:].hex()} => "
                   + ("x" + t["privateKeyInfo"] if t["valid"] else "fail"))

FORMATS = {"rooterberg-scrypt": rooterberg_scrypt, "rooterberg-pkcs8": rooterberg_pkcs8,
           "botan-scrypt": lambda path: botan_scrypt(path, lambda n: n <= 2 ** 14),
           "botan-scrypt-large": lambda path: botan_scrypt(path, lambda n: 2 ** 14 < n < 2 ** 23), "scrypt-js": scrypt_js}
