import json, re
from common import rsp

def bits(h, n):
    """The first n bits of a string in hexadecimal."""
    return "b" + format(int("1" + h, 16), "b")[1:n + 1]

def both(mode, cipher, iv, p, c):
    head = f"{cipher} {iv}".strip()
    yield f"{mode}-Encryption {head} {p} => {c}\n{mode}-Decryption {head} {c} => {p}"

def mode(name):
    """The operation and the arguments between the cipher and the IV: the segment size of CFB, and for CTR the
    number of bits that are incremented."""
    m, s = re.search(r"(ECB|CBC(?:-CS\d)?|CFB|OFB|CTR)(\d*)", name.upper()).groups()
    return m, {"CFB": s + " ", "CTR": "128 "}.get(m, "")

def appendix_f(path):
    """Each example with AES, and with the printed input and output blocks as the cipher, which no other input
    block passes. The printed pairs are also vectors for ECB."""
    for part in re.split(r"^(?=F\.\d\.\d+ )", open(path).read(), flags=re.M)[1:]:
        name, m, s = part.split()[1], *mode(part.split()[1])
        get = lambda field: re.findall(rf"^{field} +(\w+)", part, re.M)
        key = "".join(re.search(r"Key((?:\s+[0-9a-f]{16,})+)", part)[1].split())
        form = "b" if s == "1 " else "x"
        p, c = (form + "".join(get(f)) for f in ("Plaintext", "Ciphertext"))
        iv = "".join(f"{s}x{v}" for v in get("IV") + get(r"Init\. Counter"))
        i, o = get("Input Block"), get("Output Block")
        a, b = (p, c) if name.endswith("Encrypt") else (c, p)
        if name.endswith("Decrypt") and m in ("ECB", "CBC"):
            i, o = o, i
        yield f"# {' '.join(part.split()[:2])}"
        for cipher in "x" + key, "128 x" + "".join(map(str.__add__, i, o)):
            yield " ".join(f"{m}-{name.split('.')[1]}ion {cipher} {iv} {a} => {b}".split())
        yield f"ECB-Encryption x{key} x{''.join(i)} => x{''.join(o)}"

def cavp(path):
    m, s = mode(path.split("/")[-1])
    form = "b" if s == "1 " else "x"
    for r in rsp(path):
        iv = f"{s}x{r['IV']}" if "IV" in r else ""
        yield from both(m, "x" + r["KEY"], iv, form + r["PLAINTEXT"], form + r["CIPHERTEXT"])

def tdes(*keys):
    from cryptography.hazmat.decrepit.ciphers.algorithms import TripleDES
    from cryptography.hazmat.primitives.ciphers import Cipher, modes
    encrypt = Cipher(TripleDES(bytes.fromhex("".join(keys))), modes.ECB()).encryptor().update
    return lambda x: int.from_bytes(encrypt(x.to_bytes(8)))

def book(b, cipher, inputs):
    """A cipher on blocks of b bits, given by its values on these inputs."""
    return f"{b} x" + "".join(f"{x:0{b // 4}x}{cipher(x):0{b // 4}x}" for x in inputs)

def inputs(m, s, b, cipher, iv, p, c):
    """The input blocks of the forward cipher function, for strings of bits p and c."""
    cut = lambda x: [int(x[i:i + b], 2) for i in range(0, len(x), b)]
    if m == "ECB":
        return cut(p)
    if m == "CBC":
        return [x ^ y for x, y in zip(cut(p), [iv] + cut(c))]
    if m == "CFB":
        return [int((f"{iv:0{b}b}" + c)[i:i + b], 2) for i in range(0, len(c), s)]
    found = [iv]
    for _ in cut(p)[1:]:
        found.append(cipher(found[-1]))
    return found

def cavp_tdes(path):
    """Blocks of 64 bits. The values of the cipher come from the package cryptography."""
    m, s = mode(path.split("/")[-1])
    for r in rsp(path):
        cipher = tdes(r["KEY1"], r["KEY2"], r["KEY3"])
        p, c = ("b" + r[f] if s == "1 " else bits(r[f], 4 * len(r[f])) for f in ("PLAINTEXT", "CIPHERTEXT"))
        table = book(64, cipher, inputs(m, int(s or 0), 64, cipher, int(r.get("IV", "0"), 16), p[1:], c[1:]))
        form = "b" if s == "1 " else "x"
        yield from both(m, table, f"{s}x{r['IV']}" if "IV" in r else "", form + r["PLAINTEXT"], form + r["CIPHERTEXT"])

def acvp(path, kind, keep=lambda n: True, lengths=None):
    data = json.load(open(path))
    m, s = mode(data["algorithm"])
    for g in data["testGroups"]:
        for t in g["tests"] if g["testType"] == kind else []:
            if lengths and t["payloadLen"] not in lengths:
                continue
            form = (lambda h: bits(h, t["payloadLen"])) if t.get("payloadLen", 0) % 8 else lambda h: "x" + h
            for n, r in enumerate(t.get("resultsArray", [t])):
                iv, p, c = f"{s}x{r['iv']} " if "iv" in r else "", form(r["pt"]), form(r["ct"])
                a, b = (p, c) if g["direction"] == "encrypt" else (c, p)
                if keep(n):
                    yield f"{m}-{g['direction'].title()}ion{'-monte' * (kind == 'MCT')} x{r['key']} {iv}{a} => {b}"

def wycheproof_cbc(path):
    """The valid cases, with the padding of PKCS #5 put on the message."""
    for g in json.load(open(path))["testGroups"]:
        for t in g["tests"]:
            if t["result"] == "valid":
                n = 16 - len(t["msg"]) // 2 % 16
                yield from both("CBC", "x" + t["key"], "x" + t["iv"], "x" + t["msg"] + n * f"{n:02x}", "x" + t["ct"])

FORMATS = {"sp800-38a-f": appendix_f, "cavp-modes": cavp, "cavp-tdes-modes": cavp_tdes, "wycheproof-cbc": wycheproof_cbc,
           "acvp-modes": lambda path: acvp(path, "AFT"), "acvp-modes-monte": lambda path: acvp(path, "MCT"),
           "acvp-modes-brief": lambda path: acvp(path, "AFT", lengths=range(129, 520)),
           "acvp-modes-monte-last": lambda path: acvp(path, "MCT", lambda n: n == 99)}
