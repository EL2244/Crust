"""Vectors for the three mechanisms and the derivation functions, and the algorithms of section 10 on bytes,
which also list the calls that a vector for TDEA makes of its cipher."""
import hashlib, hmac, json, re
from common import rsp

x = lambda s: "x" + s.hex()
xor = lambda s, t: bytes(a ^ b for a, b in zip(s, t, strict=True))
add = lambda V, *n: ((int.from_bytes(V) + sum(n)) % 256**len(V)).to_bytes(len(V))

class Hash:
    def __init__(self, name):
        self.H = lambda m: hashlib.new(name, m).digest()
        self.seedlen, self.unit = 55 if len(self.H(b"")) <= 32 else 111, 1
    def df(self, s, n):
        return b"".join(self.H(bytes([i]) + (8 * n).to_bytes(4) + s) for i in range(1, 2 + n // len(self.H(s))))[:n]
    def gen(self, n, V):
        return b"".join(self.H(add(V, i)) for i in range(1 + n // len(self.H(V))))[:n]
    def seed(self, s):
        V = self.df(s, self.seedlen)
        return V, self.df(b"\0" + V, self.seedlen), 1
    def instantiate(self, e, n, p): return self.seed(e + n + p)
    def reseed(self, W, e, a): return self.seed(b"\1" + W[0] + e + a)
    def generate(self, W, n, a):
        V, C, c = W
        V = add(V, int.from_bytes(self.H(b"\2" + V + a))) if a else V
        return self.gen(n, V), (add(V, int.from_bytes(self.H(b"\3" + V)), int.from_bytes(C), c), C, c + 1)

class Hmac:
    def __init__(self, name):
        self.H, self.L, self.unit = lambda k, m: hmac.digest(k, m, name), hashlib.new(name).digest_size, 1
    def update(self, s, K, V):
        for i in range(1 + bool(s)):
            K = self.H(K, V + bytes([i]) + s)
            V = self.H(K, V)
        return K, V
    def instantiate(self, e, n, p): return self.reseed((b"\1" * self.L, bytes(self.L)), e + n, p)
    def reseed(self, W, e, a): return *self.update(e + a, W[1], W[0])[::-1], 1
    def generate(self, W, n, a):
        (K, V), out = self.update(a, W[1], W[0]) if a else (W[1], W[0]), b""
        while len(out) < n:
            V = self.H(K, V)
            out += V
        return out[:n], (*self.update(a, K, V)[::-1], W[2] + 1)

class Ctr:
    def __init__(self, keylen, ctr_len, derive):
        self.k, self.c, self.derive, self.b, self.calls = keylen // 8, ctr_len, derive, 8 + 8 * (keylen != 168), {}
        self.seedlen, self.unit = self.k + self.b, 8 if derive else 1
    def E(self, K, X):
        from cryptography.hazmat.decrepit.ciphers.algorithms import TripleDES
        from cryptography.hazmat.primitives.ciphers import Cipher, algorithms, modes
        # Each byte of a TDEA key has seven bits of K and a parity bit, which the cipher ignores.
        wide = bytes((int.from_bytes(K) >> 7 * i & 127) * 2 for i in range(23, -1, -1))
        Y = Cipher(TripleDES(wide) if self.b == 8 else algorithms.AES(K), modes.ECB()).encryptor().update(X)
        self.calls[K + X] = Y
        return Y
    def bcc(self, K, s):
        Y = bytes(self.b)
        for i in range(0, len(s), self.b):
            Y = self.E(K, xor(Y, s[i:i + self.b]))
        return Y
    def df(self, s, n):
        S = len(s).to_bytes(4) + n.to_bytes(4) + s + b"\x80"
        S += bytes(-len(S) % self.b)
        T = b"".join(self.bcc(bytes(range(self.k)), i.to_bytes(4).ljust(self.b, b"\0") + S)
                     for i in range(-(-self.seedlen // self.b)))
        K, X, out = T[:self.k], T[self.k:self.seedlen], b""
        while len(out) < n:
            X = self.E(K, X)
            out += X
        return out[:n]
    def inc(self, V):
        v = int.from_bytes(V)
        return (v - v % 2**self.c + (v + 1) % 2**self.c).to_bytes(self.b)
    def stream(self, K, V, n):
        out = b""
        while len(out) < n:
            V = self.inc(V)
            out += self.E(K, V)
        return out[:n], V
    def update(self, s, K, V):
        T = xor(self.stream(K, V, self.seedlen)[0], s)
        return T[:self.k], T[self.k:]
    def instantiate(self, e, n, p):
        return self.reseed((bytes(self.b), bytes(self.k)), e + n * self.derive, p)
    def reseed(self, W, e, a):
        s = self.df(e + a, self.seedlen) if self.derive else xor(e, a.ljust(self.seedlen, b"\0"))
        return *self.update(s, W[1], W[0])[::-1], 1
    def generate(self, W, n, a):
        V, K, c = W
        s = self.df(a, self.seedlen) if a and self.derive else a.ljust(self.seedlen, b"\0")
        if a:
            K, V = self.update(s, K, V)
        out, V = self.stream(K, V, n)
        return out, (*self.update(s, K, V)[::-1], c + 1)

def groups(path):
    j = json.load(open(path))
    return ((j["algorithm"], g, t) for g in j["testGroups"] for t in g["tests"])

def table(g, t):
    m, raw = Ctr(168, g.get("counterFieldLen", 64), g["derFunc"]), bytes.fromhex
    W = m.instantiate(raw(t["entropyInput"]), raw(t["nonce"]), raw(t["persoString"]))
    for o in t["otherInput"]:
        e, a = raw(o["entropyInput"]), raw(o["additionalInput"])
        if e:
            W, a = m.reseed(W, e, a), b""
        if o["intendedUse"] == "generate":
            W = m.generate(W, g["returnedBitsLen"] // 8, a)[1]
    return x(b"".join(k + y for k, y in m.calls.items()))

def acvp_drbg(path, tdea, groups=groups):
    for algorithm, g, t in groups(path):
        mode, p, most = g["mode"].replace("SHA2", "SHA"), int(g["predResistance"]), g["entropyInputLen"]
        if (mode == "TDES") != tdea:
            continue
        op, least = f"DRBG-{'Hash' if algorithm == 'hashDRBG' else 'HMAC'}-{mode}", 112
        if algorithm == "ctrDRBG":
            cipher = table(g, t) if tdea else mode[4:]
            op = f"DRBG-CTR{'-df' * g['derFunc']} {cipher} {g.get('counterFieldLen', 64 if tdea else 128)}"
            least = 112 if g["derFunc"] else most
        call = f"112 {least} {most} {p}"
        line = (f"{op} 112 {p} {most} {g['nonceLen']} {g['persoStringLen']} {g['additionalInputLen']} "
                f"{g['returnedBitsLen']} 2 1 x{t['entropyInput']} 1 x{t['nonce']} 112 {p} x{t['persoString']}")
        result = f"{call} 0"
        for i, o in enumerate(t["otherInput"], 1 - len(t["otherInput"])):
            if o["entropyInput"]:
                line, result = f"{line} x{o['entropyInput']}", f"{result} {call}"
            line += f" 2 0 {p}" if o["intendedUse"] == "reSeed" else f" {3 + (i < 0)} 0 {g['returnedBitsLen']} 112 {p}"
            line += f" x{o['additionalInput']}"
            result += " 0" if i < 0 else f" x{t['returnedBits'].lower()}"
        yield g["tgId"], f"{line} => {result}"

def case(algorithm, mode, derive, e, n, p, out, steps, group):
    """A test in the form of ACVP. A step is an entropy input, an additional input and whether it only reseeds."""
    longest = lambda *s: 4 * max(map(len, s))
    g = {"tgId": group, "mode": mode, "derFunc": derive, "predResistance": any(e and not r for e, _, r in steps),
         "entropyInputLen": longest(e, *(e for e, _, _ in steps)), "nonceLen": longest(n), "persoStringLen": longest(p),
         "additionalInputLen": longest(*(a for _, a, _ in steps)), "returnedBitsLen": longest(out)}
    other = [{"entropyInput": e, "additionalInput": a, "intendedUse": "reSeed" if r else "generate"} for e, a, r in steps]
    return algorithm, g, {"entropyInput": e, "nonce": n, "persoString": p, "otherInput": other, "returnedBits": out}

def openssl(path):
    for group, text in enumerate(open(path).read().split("\nRAND = ")[1:]):
        r = dict(re.findall(r"^([\w.]+) = (\S*)", text, re.M))
        algorithm = {"CTR": "ctrDRBG", "HASH": "hashDRBG", "HMAC": "hmacDRBG"}[text.split("-")[0]]
        for i in range(15):
            if f"Output.{i}" in r:
                f = lambda name: r.get(f"{name}.{i}", "")
                steps = [(f("ReseedEntropy"), f("ReseedAdditionalInput"), True)] * bool(f("ReseedEntropy")) + [
                    (f("EntropyPredictionResistance" + c), f("AdditionalInput" + c), False) for c in "AB"]
                yield case(algorithm, r.get("Digest") or r["Cipher"][:7], "DerivationFunction" in r, f("Entropy"),
                           f("Nonce"), f("PersonalisationString"), f("Output"), steps, group)

def boringssl(path):
    """AES-256, with the derivation function if there is a nonce."""
    for r in rsp(path):
        steps = [(r["EntropyInputReseed"], r["AdditionalInputReseed"], True), ("", r["AdditionalInput1"], False),
                 ("", r["AdditionalInput2"], False)]
        yield case("ctrDRBG", "AES-256", "Nonce" in r, r["EntropyInput"], r.get("Nonce", ""),
                   r["PersonalizationString"], r["ReturnedBits"], steps, 0)

def botan(path):
    """The seed material stands as one string, which enters as the entropy input."""
    for group, text in enumerate(re.split(r"^\[", open(path).read(), flags=re.M)[1:]):
        for record in text.split("\nEntropyInput =")[1:]:
            r = dict(re.findall(r"^(\w*) *=? *(\w*)$", record, re.M), e=record.split()[0])
            steps = [(r["EntropyInputReseed"], "", True), ("", r.get("AdditionalInput1", ""), False),
                     ("", r.get("AdditionalInput2", ""), False)]
            yield case("hmacDRBG", text.split("]")[0].replace("2-2", "2/2"), False, r["e"], "", "", r["Out"], steps, group)

def cavp_records(path):
    for group, text in enumerate(re.split(r"^\[(?=SHA)", open(path).read(), flags=re.M)[1:]):
        for test in text.split("COUNT")[1:]:
            yield group, text.split("]")[0], lambda name, test=test: re.findall(rf"^\s*{name} = *(\w*)", test, re.M)

def cavp(path):
    for group, H, f in cavp_records(path):
        steps = [(*f("EntropyInputReseed"), *f("AdditionalInputReseed"), True), *(("", a, False) for a in f("AdditionalInput"))]
        yield case("hashDRBG", H, False, *f("EntropyInput"), *f("Nonce"), *f("PersonalizationString"), *f("ReturnedBits"),
                   steps, group)

def cavp_states(path):
    """The working states after instantiation, reseeding and the second request."""
    for group, H, f in cavp_records(path):
        W = [f"x{V} x{C} {c}" for V, C, c in zip(f("V"), f("C"), f("reseed counter"))]
        one, out = lambda name: "x" + f(name)[-1], f("ReturnedBits")[0]
        yield group, f"Hash-instantiate-{H} {one('EntropyInput')} {one('Nonce')} {one('PersonalizationString')} => {W[0]}"
        yield group, f"Hash-reseed-{H} {W[0]} {one('EntropyInputReseed')} {one('AdditionalInputReseed')} => {W[1]}"
        yield group, f"Hash-generate-{H} 2 {W[2]} {4 * len(out)} {one('AdditionalInput')} => x{out} {W[3]}"

def acvp_df(path):
    for _, g, t in groups(path):
        out = f"{4 * len(t['requestedBits'])} => x{t['requestedBits'].lower()}"
        if "hashAlg" in g:
            s = format(int("1" + t["payload"], 16), "b")[1:1 + t["payloadLen"]]
            yield g["tgId"], f"Hash_df-{g['hashAlg'].replace('SHA2', 'SHA')} b{s} {out}"
        else:
            yield g["tgId"], f"Block_Cipher_df {g['keyLen']} x{t['inputString']} {out}"

every = lambda cases: [line for _, line in cases]
shortest = lambda cases: dict(sorted(cases, key=lambda c: -len(c[1]))).values()
FORMATS = {"acvp-drbg": lambda p: every(acvp_drbg(p, False)), "acvp-drbg-first": lambda p: shortest(acvp_drbg(p, False)),
           "acvp-drbg-tdea": lambda p: every(acvp_drbg(p, True)), "acvp-drbg-tdea-first": lambda p: shortest(acvp_drbg(p, True)),
           "acvp-df": lambda p: every(acvp_df(p)), "acvp-df-first": lambda p: shortest(acvp_df(p)),
           "openssl-drbg": lambda p: every(acvp_drbg(p, False, openssl)),
           "openssl-drbg-first": lambda p: shortest(acvp_drbg(p, False, openssl)),
           "cavp-drbg": lambda p: every(acvp_drbg(p, False, cavp)), "cavp-drbg-states": lambda p: every(cavp_states(p)),
           "boringssl-drbg": lambda p: every(acvp_drbg(p, False, boringssl)),
           "botan-drbg": lambda p: every(acvp_drbg(p, False, botan))}
