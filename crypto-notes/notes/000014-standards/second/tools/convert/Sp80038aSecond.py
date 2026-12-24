import json, re
from common import rsp

def string(h, n=None):
    """The first n bits of a hexadecimal string, as bytes if they are whole bytes."""
    n = 4 * len(h) if n is None else n
    return "x" + h[:n // 4].lower() if n % 8 == 0 else "b" + format(int(h, 16), f"0{4 * len(h)}b")[:n]

def both(op, head, p, c):
    yield f"second.{op}-Encrypt {head} {p} => {c}"
    yield f"second.{op}-Decrypt {head} {c} => {p}"

def mode(name, key, iv, p, c):
    op, s = re.fullmatch(r"(CBC(?:-CS\d)?|CFB)(\d*)", name).groups()
    return both(op, f"x{key} {s} x{iv}".replace("  ", " "), p, c)

def keystream(key, m, first, p, c, n):
    stream = format(int(p, 16) ^ int(c, 16), f"0{4 * len(p)}b")[:n]
    return f"second.keystream x{key} {m} {n} x{first} => b{stream}"

def text(path):
    """Appendix F: the examples of CBC and CFB, and the counter blocks in those of CTR."""
    form = r"^F[.\d]+ (\w+)-AES\d+\.\w+ *\n(.*?)(?=^F[.\d]+ |\Z)"
    for name, body in re.findall(form, open(path).read(), re.M | re.S):
        field = lambda f: re.findall(rf"^{f}\s+([0-9a-f]+) *$", body, re.M)
        key = "".join(re.findall(r"[0-9a-f]{16,}", re.split("IV|Init", body)[0]))
        p, c = "".join(field("Plaintext")), "".join(field("Ciphertext"))
        if name == "CTR":
            T = field("Input Block")
            for m in 16, 128:
                yield f"second.counters {string(f'{2**m - 1:032x}')} 4 x{T[0]} => x" + " x".join(T)
                yield keystream(key, m, T[0], p, c, 512)
        elif name[:3] in ("CBC", "CFB"):
            form = "b" if name == "CFB1" else "x"
            yield from mode(name, key, field("IV")[0], form + p, form + c)

def cavp(path):
    name = re.search(r"(CBC|CFB128|CFB1|CFB8)[A-Z]\w+\.rsp", path)[1]
    form = "b" if name == "CFB1" else "x"
    for r in rsp(path):
        yield from mode(name, r["KEY"], r["IV"], form + r["PLAINTEXT"], form + r["CIPHERTEXT"])

def rfc3686(path):
    for r in rsp(path):
        yield keystream(r["KEY"], 32, r["IV"], r["PLAINTEXT"], r["CIPHERTEXT"], 4 * len(r["PLAINTEXT"]))

def acvp(path, keep=lambda t: True):
    """The tests of single messages."""
    data = json.load(open(path))
    name = data["algorithm"][len("ACVP-AES-"):]
    for t in (t for g in data["testGroups"] if g["testType"] != "MCT" for t in g["tests"] if keep(t)):
        n = t.get("payloadLen", 4 * len(t["pt"]))
        if name == "CTR":
            yield keystream(t["key"], 32, t["iv"], t["pt"], t["ct"], n)
        else:
            yield from mode(name, t["key"], t["iv"], string(t["pt"], n), string(t["ct"], n))

def monte_carlo(path):
    """Each round of the Monte Carlo tests of CFB as one message of 1000 segments. An outside AES gives the message,
    and the published results are its last output segments, which make up the next IV."""
    from cryptography.hazmat.primitives.ciphers import Cipher, algorithms, modes
    data = json.load(open(path))
    s = int(data["algorithm"][len("ACVP-AES-CFB"):])
    for g in (g for g in data["testGroups"] if g["testType"] == "MCT"):
        encrypt = g["direction"] == "encrypt"
        rounds = g["tests"][0]["resultsArray"]
        for r, after in zip(rounds[::10], rounds[1::10]):
            aes = Cipher(algorithms.AES(bytes.fromhex(r["key"])), modes.ECB()).encryptor().update
            segment = lambda h: int(h, 16) >> 4 * len(h) - s
            iv = state = int(r["iv"], 16)
            given, result = [segment(r["pt" if encrypt else "ct"])], []
            for j in range(1000):
                result.append(given[j] ^ int.from_bytes(aes(state.to_bytes(16))) >> 128 - s)
                state = (state << s | (result if encrypt else given)[j]) % 2**128
                given.append(iv >> 128 - s * (j + 1) & 2**s - 1 if j < 128 // s else result[j - 128 // s])
            show = lambda X: "".join(format(x, f"0{s}b") for x in X)
            assert int(show(result[-128 // s:]), 2) == int(after["iv"], 16)
            assert result[-1] == segment(r["ct" if encrypt else "pt"])
            yield f"second.CFB-{g['direction'].title()} x{r['key']} {s} x{r['iv']} b{show(given[:-1])} => b{show(result)}"

FORMATS = {"second-38a-text": text, "second-38a-cavp": cavp, "second-38a-rfc3686": rfc3686, "second-38a-acvp": acvp,
           "second-38a-acvp-short": lambda path: acvp(path, lambda t: t["payloadLen"] <= 2048),
           "second-38a-acvp-long": lambda path: acvp(path, lambda t: t["payloadLen"] > 2048),
           "second-38a-monte-carlo": monte_carlo}
