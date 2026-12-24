import csv, json, os, re

x = lambda s: "x" + s.encode().hex()

def records(path):
    """The records of Appendices J and K. A value goes on in indented lines, and "+ I *" begins its second part."""
    fields, key = {}, None
    for line in list(open(path)) + [""]:
        if m := re.fullmatch(r" {3}(\S+) *= ?(.*)", line.rstrip("\n")):
            key = m[1]
            fields[key] = m[2]
        elif line.strip() and key:
            fields[key] += line.strip().replace("+ I * ", " ")
        elif key:
            if "msg" in fields:
                yield dict(fields)
                del fields["msg"]
            key = None

def appendix(path):
    number = lambda s: " ".join(str(int(part, 16)) for part in s.split())
    for r in records(path):
        point = lambda P: f"{number(r[P + '.x'])} {number(r[P + '.y'])}"
        if "uniform_bytes" not in r:
            suite, pairs = r["suite"], [("u[0]", "Q0"), ("u[1]", "Q1")] if "_RO_" in r["suite"] else [("u[0]", "Q")]
            yield f"{suite} {x(r['dst'])} {x(r['msg'])} => {point('P')}"
            yield f"{suite}field {x(r['dst'])} {x(r['msg'])} {len(pairs)} => {' '.join(number(r[u]) for u, _ in pairs)}"
            yield from (f"{suite}map {number(r[u])} => {point(Q)}" for u, Q in pairs)
            if "G2" in suite and "_NU_" in suite:
                yield f"clear-G2 {point('Q')} => {point('P')} {point('P')}"
        else:
            op = r["name"][-3:] + "-" + r["hash"].replace("SHA2", "SHA-2").replace("SHA5", "SHA-5")
            dst, n = "x" + r["DST_prime"][:-2], int(r["len_in_bytes"], 16)
            for kind in ["tag"] + ["short"] * (len(r["DST"]) > 255):
                yield f"{kind}-{op} {r['k'] * op.startswith('xof')} {x(r['DST'])} => {dst}"
            yield f"{op} {x(r['msg'])} {dst} {n} => x{r['uniform_bytes']}"
            if op.startswith("xmd") and n == 32:
                # A function that is known on msg_prime only, so that b_1 is hashed from its value there.
                L = 32 if "256" in op else 64
                b0, b1 = "ab" * L, "cd" * L
                yield (f"xmd-table {2 * L} {L} 2000 3 {x(r['msg'])} {dst} 32 x{r['msg_prime']} x{b0} "
                       f"x{b0}01{r['DST_prime']} x{b1} => x{b1[:64]}")

def wycheproof_g2(path):
    """The expected point is compressed: flags in the first three bits, then the parts of x, the second first."""
    for group in json.load(open(path))["testGroups"]:
        for t in group["tests"]:
            e = int(t["expected"], 16)
            yield f"G2-compressed {x(group['dst'])} x{t['msg']} => {e % 2**384} {e // 2**384 % 2**381} b{e >> 765 & 1}"

P = 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab

def botan(path):
    """Records on the curves in groups.txt run as new suites, with the Z that H.2 finds, and those with the curves
    and hash functions of section 8 as its suites."""
    Z = {"secp384r1": -12, "brainpool256r1": -2, "brainpool384r1": -5, "brainpool512r1": 7, "numsp512d1": -4}
    fields = lambda path: (map(str.strip, line.split("=")) for line in open(path) if "=" in line)
    curves, r = {}, {}
    for key, value in fields(os.path.dirname(path) + "/groups.txt"):
        if key == "Name":
            name = value
        else:
            curves.setdefault(name, []).append(int(value, 0))
    for r["key"], value in fields(path):
        r[r["key"]] = value
        if r["key"] == "Point":
            n, kind = len(value) // 2, "RO" if "_RO_" in r["Domain"] else "NU"
            rest = f"{x(r['Domain'])} x{r['Input'].lower()} => {int(value[2:n + 1], 16)} {int(value[n + 1:], 16)}"
            if r["Group"] in curves:
                p, a, b = curves[r["Group"]]
                yield f"new-suite-{r['Hash']} {p} {a % p} {b} {Z[r['Group']] % p} {p.bit_length() // 2} b{int(kind == 'RO')} {rest}"
            if r["Group"][:4] == "secp" and r["Group"] + r["Hash"] != "secp384r1SHA-512":
                yield f"P{r['Group'][4:7]}_XMD:{r['Hash']}_SSWU_{kind}_ {rest}"

def besu(path):
    """EIP-2537 maps an element and clears the cofactor. Its encoding errors are left out."""
    number = lambda s: " ".join(str(int(s[i:i + 128], 16)) for i in range(0, len(s), 128))
    for r in csv.DictReader(open(path)):
        if r["result"]:
            yield f"BLS12381G{len(r['input']) // 128}_XMD:SHA-256_SSWU_NU_map-clear {number(r['input'])} => {number(r['result'])}"

def ethereum(path):
    number = lambda a: " ".join(str(int(s, 16)) for s in a)
    for t in json.load(open(path)):
        yield (f"BLS12381G{t['group']}_XMD:SHA-256_SSWU_NU_map-clear {number(t['input'])} => "
               f"{number(t['expected']) if t['expected'] else 'fail'}")

def zkcrypto(path):
    """The mapping to E' of 8.8.1. The values are multiplied by 2^384, and the point is (x / z, y / z)."""
    A = 0x144698a3b8e9433d693a02c96d4982b0ea985383ee66a8d8e8981aefd881ac98936f8da0e0f97f5cf428082d584c1d
    B = 0x12e2908d11688030018b12e8753eee3b2016c1f0f24f4070a0b9c14fcef35ef55a23215a316ceaa5d1cc48e98e172be0
    for t in json.load(open(path)):
        u, z = int(t["u"], 16) * pow(2, -384, P) % P, pow(int(t["z"], 16), -1, P)
        y = int(t["y"], 16) if "y" in t else -int(t["-y"], 16)
        for op in "sswu", "sswu-F", "sswu-3":
            yield f"{op}-1 {P} 11 {A} {B} {u} => {int(t['x'], 16) * z % P} {y * z % P}"

def constantine(path):
    """The Shallue-van de Woestijne method on the curves of 8.8, after the hash_to_field of those suites.
    For G2 the search for Z begins at I."""
    file = json.load(open(path))
    number = lambda s: " ".join(str(int(part, 16)) for part in s.split(","))
    g = file["curve"][-1]
    field, A, B = (f"1 {P} {P - 1}", "0", "4") if g == "1" else (f"2 {P} {P - 1} 1 1", "0 0", "4 4")
    yield f"find-svdw-{field.rsplit(' ', int(g))[0]} {A} {B} {'1' if g == '1' else '0 1'} => {number(file['Z'])}"
    for t in file["vectors"]:
        yield f"BLS12381G{g}_XMD:SHA-256_SSWU_RO_field {x(file['dst'])} {x(t['msg'])} 2 => {' '.join(map(number, t['u']))}"
        for u, Q in zip(t["u"], (t["Q0"], t["Q1"])):
            Q = f"{number(Q['x'])} {number(Q['y'])}"
            yield f"svdw-{field} {A} {B} {number(file['Z'])} {number(u)} => {Q} {Q}"

def signatures(path):
    """A BLS signature is the multiple of the hashed message by the secret key, compressed as above."""
    for line in open(path):
        sk, msg, sig = line.strip().split(":")
        g, e = len(sig) // 96, int(sig, 16)
        parts = f"{e % 2**381}" if g == 1 else f"{e % 2**384} {e // 2**384 % 2**381}"
        yield (f"G{g}-multiple {x(f'BLS_SIG_BLS12381G{g}_XMD:SHA-256_SSWU_RO_NUL_')} x{msg} {int(sk, 16)} => "
               f"{parts} b{e >> 384 * g - 3 & 1}")

def monocypher(path):
    """An input of 254 bits and the first coordinate of its image on curve25519, both little-endian."""
    for u, s in re.findall(r"^(\w+):\n(\w+):", open(path).read(), re.M):
        u, s = (int.from_bytes(bytes.fromhex(a), "little") for a in (u, s))
        yield f"curve25519_XMD:SHA-512_ELL2_NU_map-x {u % 2**254} => {s}"

FORMATS = {"monocypher-elligator": monocypher,
           "botan-h2c": botan, "besu-map": besu, "ethereum-map": ethereum, "zkcrypto-swu": zkcrypto,
           "constantine-svdw": constantine, "bls-signatures": signatures,
           "rfc9380": appendix, "wycheproof-hash-to-g2": wycheproof_g2}
