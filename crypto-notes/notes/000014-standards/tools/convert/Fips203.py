import gzip, hashlib, json, re

def tests(path):
    for group in json.load(open(path))["testGroups"]:
        for t in group["tests"]:
            yield group, {k: "x" + v.lower() if isinstance(v, str) and re.fullmatch("[0-9a-fA-F]*", v) else v
                          for k, v in t.items()}

def acvp_mlkem(path):
    for g, t in tests(path):
        p, function = g["parameterSet"], g.get("function")
        if function is None:
            yield p, f"{p}.KeyGen_internal {t['d']} {t['z']} => {t['ek']} {t['dk']}"
        elif function == "encapsulation":
            yield (p, function), f"{p}.Encaps_internal {t['ek']} {t['m']} => {t['k']} {t['c']}"
        elif function == "decapsulation":
            yield (p, t["reason"]), f"{p}.Decaps_internal {t['dk']} {t['c']} => {t['k']}"
        else:
            key = t[function[0] + "k"]
            yield (p, t["reason"]), f"{p}.{function[0].upper()}{function[1:]} {key} => {key if t['testPassed'] else 'fail'}"

def acvp_mlkem_parts(path):
    """What the first key and the first encapsulation of each parameter set imply for the other algorithms."""
    seen, x, raw = set(), lambda b: "x" + b.hex(), lambda s: bytes.fromhex(s[1:])
    for g, t in tests(path):
        p, function = g["parameterSet"], g.get("function")
        if function not in (None, "encapsulation") or p in seen:
            continue
        seen.add(p)
        ek, dk = t["ek"], t["dk"]
        k384 = len(raw(ek)) - 32
        if function is None:
            d, z = t["d"], t["z"]
            yield f"{p}.K-PKE.KeyGen {d} => {ek} {x(raw(dk)[:k384])}"
            yield f"{p}.KeyGen {d} {z} => {ek} {dk}"
            yield from (f"{p}.KeyGen {a} {b} => fail" for a, b in ((d, "fail"), ("fail", z), ("fail", "fail")))
            yield f"{p}.KeyPairCheck {ek} {dk} {d} {z} {d} => {ek} {dk}"
            yield f"{p}.KeyPairCheck {ek} {dk} {d} {d} {d} => fail"
            continue
        m, c = t["m"], t["c"]
        r = hashlib.sha3_512(raw(m) + hashlib.sha3_256(raw(ek)).digest()).digest()[32:]
        yield f"{p}.K-PKE.Encrypt {ek} {m} {x(r)} => {c}"
        yield f"{p}.K-PKE.Decrypt {x(raw(dk)[:k384])} {c} => {m}"
        yield f"{p}.Encaps {ek} fail => fail"
        yield from (f"{p}.CiphertextCheck {a} => {b}" for a, b in ((c, c), (c[:-2], "fail"), (c + "00", "fail")))
        yield f"{p}.KeyPairCheck {ek} {dk} {m} => {ek} {dk}"
        # Pairs that fail one step only. The first has a coefficient t + q in place of t, in both keys.
        i = next(i for i in range(0, k384, 3) if raw(ek)[i] + 256 * (raw(ek)[i + 1] % 16) < 4096 - 3329)
        big = (int.from_bytes(raw(ek), "little") + (3329 << 8 * i)).to_bytes(k384 + 32, "little")
        yield f"{p}.KeyPairCheck {x(big)} {x(raw(dk)[:k384] + big + hashlib.sha3_256(big).digest() + raw(dk)[-32:])} {m} => fail"
        yield f"{p}.KeyPairCheck {ek} {dk}00 {m} => fail"
        yield f"{p}.KeyPairCheck {ek} {x(bytes(k384) + raw(dk)[k384:])} {m} => fail"

def wycheproof_mlkem(path):
    for g, t in tests(path):
        p, result = g["parameterSet"], lambda *ks: " ".join(t[k] for k in ks) if t["result"] == "valid" else "fail"
        kind = t["result"], tuple(t.get("flags", [])), re.sub(r"\d+", "", t.get("comment", ""))
        yield kind, {
            "MLKEMKeyGen": lambda: f"{p}.KeyGen {t['seed'][:65]} x{t['seed'][65:]} => {result('ek', 'dk')}",
            "MLKEMEncapsTest": lambda: f"{p}.Encaps {t['ek']} {t['m']} => {result('K', 'c')}",
            "MLKEMDecapsValidationTest": lambda: f"{p}.Decaps {t['dk']} {t['c']} => {result('K')}",
            "MLKEMTest": lambda: f"{p}.Decaps-seed {t['seed']} {t['c']} => {result('ek', 'K')}"}[g["type"]]()

def kat_mlkem(path):
    p = "ML-KEM-" + re.search(r"(\d+)\.rsp", path)[1]
    for record in open(path).read().split("count = ")[1:]:
        r = dict(re.findall(r"(\w+) = (\w+)", record))
        yield f"{p}.KeyGen x{r['d']} x{r['z']} => x{r['pk']} x{r['sk']}"
        yield f"{p}.Encaps x{r['pk']} x{r['msg']} => x{r['ss']} x{r['ct']}"
        yield f"{p}.Decaps x{r['sk']} x{r['ct']} => x{r['ss']}"
        yield f"{p}.Decaps x{r['sk']} x{r['ct_n']} => x{r['ss_n']}"

def cctv_fields(path):
    """The parameter set and the first value under each name. The second value named r is y."""
    fields = {}
    for line in open(path, encoding="utf-8"):
        name, *_, value = line.strip().split(" = ")
        fields.setdefault("y" if name == "r" and name in fields else name, value)
    return re.search(r"ML-KEM-\d+", path)[0], fields

def cctv_keys(path):
    """The draft derives ρ and σ from d alone, so that keys are taken as given."""
    p, f = cctv_fields(path)
    if "ek" in f:
        yield f"{p}.Encaps x{f['ek']} x{f['m']} => x{f['K']} x{f['c']}"
        yield f"{p}.KeyPairCheck x{f['ek']} x{f['dk']} x{f['m']} => x{f['ek']} x{f['dk']}"
    yield f"{p}.Decaps x{f['dk']} x{f['c']} => x{f['K']}"

def cctv_intermediate(path):
    p, f = cctv_fields(path)
    k, η1, du, dv = {"512": (2, 3, 10, 4), "768": (3, 2, 10, 4), "1024": (4, 2, 11, 5)}[p[7:]]
    def ints(name, d=12):
        if f[name][0] == "{":
            return [int(c) for c in f[name][1:-1].split(",")]
        n = int.from_bytes(bytes.fromhex(f[name]), "little")
        return [n >> d * i & (1 << d) - 1 for i in range(len(f[name]) * 4 // d)]
    array = lambda a: "x" + b"".join(c.to_bytes(2, "little") for c in a).hex()
    a = lambda name, i=None: array(ints(name) if i is None else ints(name)[256 * i:256 * i + 256])
    ρ, σ, r, m, c, ek, dk = (f[n] for n in ("ρ", "σ", "r", "m", "c", "ek", "dk"))
    yield f"G x{f['d']} => x{ρ} x{σ}"
    for i in range(k):
        for j in range(k):
            yield f"SampleNTT x{ρ}{j:02x}{i:02x} => {a('A', k * i + j)}"
            yield f"SampleNTT x{ρ}{i:02x}{j:02x} => {a('A^T', k * i + j)}"
        for η, seed, N, name in (η1, σ, i, "s"), (η1, σ, k + i, "e"), (η1, r, i, "y"), (2, r, k + i, "e1"):
            yield f"noise {η} x{seed} x{N:02x} => {a(name, i)}"
        for x, y in ("s", "dkPKE"), ("e", "NTT(e)"), ("y", "NTT(r)"), ("uᵈ", "NTT(uᵈ)"):
            yield f"NTT {a(x, i)} => {a(y, i)}"
            yield f"NTTinv {a(y, i)} => {a(x, i)}"
    yield f"noise 2 x{r} x{2 * k:02x} => {a('e2')}"
    yield f"NTT {a('s[0]')} => {a('NTT(s[0])')}"
    for d, listed, encoded in ((12, "A[0, 0]", "A"), (12, "s[0]", "s"), (12, "NTT(s[0])", "dkPKE"), (12, "u[0]", "u"),
                               (du, "compress(u[0])", "c1"), (dv, "compress(v)", "c2")):
        yield f"ByteEncode {d} {a(listed)} => x{f[encoded][:64 * d]}"
        yield f"ByteDecode {d} x{f[encoded][:64 * d]} => {a(listed)}"
    yield f"t {k} {a('A')} {a('dkPKE')} {a('NTT(e)')} => {a('t')}"
    yield f"u {k} {a('A')} {a('NTT(r)')} {a('e1')} => {a('u')}"
    yield f"v {k} {a('t')} {a('NTT(r)')} {a('e2')} {a('μ')} => {a('v')}"
    yield f"w {k} {a('dkPKE')} {a('uᵈ')} {a('vᵈ')} => {a('w')}"
    for d, x, y, z in (du, "u", "c1", "uᵈ"), (dv, "v", "c2", "vᵈ"), (1, "w", "m", "μ"):
        yield from (f"Compress {d} {x} => {y}" for x, y in zip(ints(x), ints(y, d)))
        yield from (f"Decompress {d} {y} => {z}" for y, z in zip(ints(y, d), ints(z)))
    yield f"H x{ek} => x{f['H(ek)']}"
    yield f"G x{m}{f['H(ek)']} => x{f['K']} x{r}"
    yield f"J x{f['z']}{c} => x{f['KBar']}"
    yield f"{p}.K-PKE.Encrypt x{ek} x{m} x{r} => x{f['c1']}{f['c2']}"
    yield f"{p}.K-PKE.Decrypt x{f['dkPKE']} x{c} => x{m}"
    yield from cctv_keys(path)

def cctv_modulus(path):
    p = re.search(r"ML-KEM-\d+", path)[0]
    for ek in gzip.open(path, "rt").read().split():
        yield f"{p}.Encaps x{ek} x{'00' * 32} => fail"

def every(cases):
    return lambda path: (line for _, line in cases(path))

def first(cases):
    """The first case of each kind."""
    return lambda path: reversed(dict(reversed(list(cases(path)))).values())

FORMATS = {"acvp-mlkem": every(acvp_mlkem), "acvp-mlkem-first": first(acvp_mlkem),
           "wycheproof-mlkem": every(wycheproof_mlkem), "wycheproof-mlkem-first": first(wycheproof_mlkem),
           "acvp-mlkem-parts": acvp_mlkem_parts, "kat-mlkem": kat_mlkem, "cctv-mlkem-keys": cctv_keys,
           "cctv-mlkem-intermediate": lambda path: dict.fromkeys(cctv_intermediate(path)), "cctv-mlkem-modulus": cctv_modulus}
