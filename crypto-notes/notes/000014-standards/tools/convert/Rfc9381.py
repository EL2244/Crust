import json, re, struct

H2C = {"SSWU": ("P256_XMD:SHA-256_SSWU_NU_", "SHA-256", "02"),
       "ELL2": ("edwards25519_XMD:SHA-512_ELL2_NU_", "SHA-512", "04")}
POINTS = [("x58" + "66" * 31, "x01" + "00" * 31),
          ("x036b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296", "x00")]  # B and the identity

def fields(text):
    """A value is hexadecimal, may begin on the next line and may go on over several."""
    return {n: re.sub(r"\s", "", v) for n, v in
            re.findall(r"^(?:In \w+: )?(\w+) = ?(?:[\w*]+ =)?\s*((?:[0-9a-f]+\b(?! ?=)\n?)*)", text, re.M)}

def appendix(path):
    """Appendices A and B."""
    text = open(path).read()
    keys = {bits: {n: int(v, 16) for n, v in fields(part).items()}
            for bits, part in re.findall(r"^(\d+)-bit key:(.*?)(?=^\d+-bit|^A\.1)", text, re.M | re.S)}
    for suite, section in re.findall(r"^[AB]\.\d\. (\S+)(.*?)(?=^[AB]\.\d|^Appendix|\Z)", text, re.M | re.S):
        for example in re.split(r"^Example \d+", section, flags=re.M)[1:]:
            f = {n: "x" + v for n, v in fields(example).items()}
            alpha, pi, beta = f["alpha"], f["pi"], f["beta"]
            yield f"hash-{suite} {pi} => {beta}"
            if "RSA" in suite:
                p, q, n, e, d = (keys[re.search(r"(\d+)-bit", example)[1]][c] for c in "pqned")
                yield f"verify-{suite} {alpha} x {pi} {n} {e} => {beta}"
                yield f"beta-{suite} {alpha} x {n} {d} => {beta}"
                yield f"prove-{suite} {alpha} x {p} {q} {d % (p - 1)} {d % (q - 1)} {pow(q, -1, p)} => {pi}"
                yield f"prove-{suite} {alpha} x {n} 1 => x00{f['EM'][1:]}"  # with the exponent 1
                continue
            number = lambda v: int.from_bytes(bytes.fromhex(v[1:]), "big" if "P256" in suite else "little")
            SK, x = (number(f["SK"]),) * 2 if "P256" in suite else (f["SK"], number(f["x"]))
            PK, H, U, V, k = f["PK"], f["H"], f["U"], f["V"], number(f["k"])
            Gamma, c, s = pi[:-96], number("x" + pi[-96:-64]), number("x" + pi[-64:])
            yield f"keys-{suite} {SK} => {x} {PK}"
            yield f"encode-{suite} {PK} {alpha} => {H}"
            yield f"nonce-{suite} {SK} {H} => {k}"
            yield f"challenge-{suite} {PK} {H} {Gamma} {U} {V} => {c}"
            yield f"decode-{suite} {pi} => {Gamma} {c} {s}"
            yield f"prove-{suite} {SK} {alpha} x => {pi}"
            yield f"beta-{suite} {SK} {alpha} x => {beta}"
            B, O = POINTS["P256" in suite]
            yield from (f"group-{suite} {k} {P} {P} => {kP} {O}" for P, kP in ((B, U), (H, V)))
            yield f"verify-{suite} {PK} {alpha} {pi} x => {beta} {beta}"
            if "k_string" in f:
                yield f"k_string-{suite} {SK} {H} => {number(f['k_string'])}"
            if ctr := re.search(r"ctr = (\d+)", example):
                yield from (f"try-{suite} {PK} {alpha} {i} => fail" for i in range(int(ctr[1])))
                yield f"try-{suite} {PK} {alpha} {ctr[1]} => {H}"
            else:
                ID, hash, byte = H2C[suite[-4:]]
                DST = "x45435652465f" + ID.encode().hex() + byte
                yield f"DST-{suite} x{ID.encode().hex()} => {DST}"
                yield f"xmd-{hash} {PK}{alpha[1:]} {DST} 48 => {f['uniform_bytes']}"
                yield f"{ID}field {DST} {PK}{alpha[1:]} 1 => {number(f['u'])}"

def ark(path):
    """The salt is the public key unless it is given. A proof with additional data has another challenge."""
    for v in json.load(open(path)):
        v.setdefault("salt", v["pk"])
        x, suite = lambda *names: "x" + "".join(v[n] for n in names), "ECVRF-P256-SHA256-TAI"
        SK, pi = int(v["sk"], 16), x("gamma", "proof_c", "proof_s")
        yield f"keys-{suite} {SK} => {SK} {x('pk')}"
        yield f"encode-{suite} {x('salt')} {x('alpha')} => {x('h')}"
        yield f"hash-{suite} {pi} => {x('beta')}"
        salted, salt = ("", "") if v["salt"] == v["pk"] else ("salted-", " " + x("salt"))
        yield f"{salted}verify-{suite} {x('pk')} {x('alpha')} {pi}{salt} => {'fail' if v['ad'] else x('beta')}"
        if not v["ad"]:
            yield f"{salted}prove-{suite} {SK} {x('alpha')} {x('salt') if salted else 'x'} => {pi}"

def cardano(path):
    """The proof is Gamma, U, V and s."""
    v, suite = dict(re.findall(r"^(\w+): (\w+)$", open(path).read(), re.M)), "ECVRF-EDWARDS25519-SHA512-ELL2"
    s = int.from_bytes(bytes.fromhex(v["pi"][192:]), "little")
    yield f"beta-{suite} x{v['sk']} x{v['alpha']} x => x{v['beta']}"
    yield f"ends-{suite} x{v['sk']} x{v['alpha']} => x{v['pi'][:64]} {s}"

def blake3(m):
    """BLAKE3 of at most 64 bytes."""
    IV = [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]
    v, w = IV + IV[:4] + [0, 0, len(m), 11], struct.unpack("<16I", m.ljust(64, b"\0"))
    for _ in range(7):
        for i in range(8):
            a, b, c, d = (4 * j + (i + j * (i // 4)) % 4 for j in range(4))
            for x, r, s in (w[2 * i], 16, 12), (w[2 * i + 1], 8, 7):
                v[a] = (v[a] + v[b] + x) % 2**32
                v[d] = ((v[d] ^ v[a]) * (2**32 + 1) >> r) % 2**32
                v[c] = (v[c] + v[d]) % 2**32
                v[b] = ((v[b] ^ v[c]) * (2**32 + 1) >> s) % 2**32
        w = [w[i] for i in (2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8)]
    return struct.pack("<8I", *(v[i] ^ v[i + 8] for i in range(8)))

def message(x):
    """The fields of a protocol buffer, by number."""
    def varint():
        nonlocal x
        n = next(i for i, b in enumerate(x) if b < 128) + 1
        value, x = sum((b & 127) << 7 * i for i, b in enumerate(x[:n])), x[n:]
        return value
    out = {}
    while x:
        tag, value = varint(), varint()
        if tag & 7 == 2:
            value, x = x[:value], x[value:]
        out.setdefault(tag >> 3, []).append(value)
    return out

def akd(path):
    """Proofs and outputs for a label at a version, fresh or stale, under the library's fixed key. The label of a
    node is the first half of the output."""
    SK, suite = "xc9afa9d845ba75166b5c215767b1d6934e50c3db36e89b127b8a622b120f6721", "ECVRF-EDWARDS25519-SHA512-TAI"
    text, domain = open(path).read(), b"ExampleLabel" * ("experimental" in path)
    alpha = lambda label, fresh, version: "x" + blake3(
        domain + struct.pack(">Q", len(label)) + label + struct.pack(">BQ", fresh, version)).hex()
    for version, node, label in re.findall(r"version: (\d+)\n.*\n.*label_val: '?(\w+).*\n.*\n.*\n.*username: '?(\w+)", text):
        yield f"beta-TAI-32 {SK} {alpha(bytes.fromhex(label), 1, int(version))} => x{node.lower()}"
    v = {k: s.strip("'") for k, s in re.findall(r"^# (.*)\n---\n(\S+)$", text, re.M)}
    cases = set()
    for name, value in v.items():
        if name == "Lookup Proof":
            m = message(bytes.fromhex(value))
            n = m[3][0]
            cases |= {(1, n, m[4][0], m[5][0]), (1, 1 << n.bit_length() - 1, m[6][0], m[7][0]), (0, n, m[8][0], m[9][0])}
        elif name.startswith("History"):
            for m in map(message, message(bytes.fromhex(value))[1]):
                cases |= {(1, m[3][0], m[4][0], m[5][0])} | ({(0, m[3][0] - 1, m[6][0], m[7][0])} if 6 in m else set())
    for fresh, version, pi, node in sorted({c[:3] + (message(message(c[3])[1][0])[1][0],) for c in cases}):
        a = alpha(bytes.fromhex(v["Label"]), fresh, version)
        yield f"prove-{suite} {SK} {a} x => x{pi.hex()}"
        yield f"verify-TAI-32 x{v['Public Key']} {a} x{pi.hex()} => x{node.ljust(32, bytes(1)).hex()}"

FORMATS = {"rfc9381": appendix, "rfc9381-ark": ark, "rfc9381-cardano": cardano, "rfc9381-akd": akd}
