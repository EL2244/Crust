import hashlib, json

def verify(name, v, C, A, M, sig, ok):
    """Both equations give this verdict, and so does section 6 where it applies."""
    r = "1" if ok else "fail"
    yield f"{name}-verify {v} x{C} x{A} x{M} x{sig} => {r} {r}"
    if name == "Ed25519" and v == 0:
        yield f"6-verify x{A} x{M} x{sig} => {r}"

def public(name, k, A):
    yield f"{name}-public x{k} => x{A} x{k} x{A}"

def sign(name, v, C, k, M, sig):
    yield f"{name}-sign {v} x{C} x{k} x{M} => x{sig}"

def wycheproof_eddsa(path):
    for group in json.load(open(path))["testGroups"]:
        name = {"edwards25519": "Ed25519", "edwards448": "Ed448"}[group["publicKey"]["curve"]]
        for t in group["tests"]:
            yield from verify(name, 0, "", group["publicKey"]["pk"], t["msg"], t["sig"], t["result"] == "valid")

def acvp_eddsa(path):
    file = json.load(open(path))
    for group in file["testGroups"]:
        name, v = group["curve"].replace("ED-", "Ed"), 2 * group.get("preHash", False)
        for t in group["tests"]:
            t = {**group, **t}
            if file["mode"] == "keyGen":
                yield from public(name, t["d"], t["q"])
            elif file["mode"] == "keyVer":
                if not t["testPassed"]:
                    yield f"{name}-decode x{t['q']} => fail"
                else:
                    yield from public(name, t["d"], t["q"])
            elif file["mode"] == "sigGen":
                yield from sign(name, v, t["context"], t["d"], t["message"], t["signature"])
            else:
                yield from verify(name, v, t.get("context", ""), t["q"], t["message"], t["signature"], t["testPassed"])

def sign_input(path):
    """Each line, and three forgeries: a zero byte after the message, and the lowest bit of R or of S inverted."""
    for line in open(path):
        sk, A, M, sm = line.strip().split(":")[:4]
        k, sig = sk[:64], sm[:128]
        yield from public("Ed25519", k, A)
        yield from sign("Ed25519", 0, "", k, M, sig)
        yield from verify("Ed25519", 0, "", A, M, sig, True)
        yield from verify("Ed25519", 0, "", A, M + "00", sig, False)
        for i in (0, 64):
            bad = sig[:i] + "%02x" % (int(sig[i:i + 2], 16) ^ 1) + sig[i + 2:]
            yield from verify("Ed25519", 0, "", A, M, bad, False)

def cctv(path):
    """A, M, the signature and the verdicts of the multiplied equation, the plain one and section 6, from the flags.
    The flag low_order_residue is for k reduced modulo L. It decides the plain equation, where k is not reduced, if A
    has no component of low order or if k and k mod L agree modulo 8L, and otherwise that verdict is None."""
    L, extra = 2**252 + 27742317777372353535851937790883648493, "ec" + "ff" * 31
    for t in json.load(open(path)):
        A, M, sig, flags = t["key"], t["msg"].encode().hex(), t["sig"], t.get("flags") or []
        k = int.from_bytes(hashlib.sha512(bytes.fromhex(sig[:64] + A + M)).digest(), "little")
        odd = [x for x, name in ((A, "A"), (sig[:64], "R")) if "non_canonical_" + name in flags]
        reduced = "low_order_residue" not in flags
        same = "low_order_component_A" not in flags or k // L % 8 == 0
        # Section 6 decodes one further string. With it, S made from another k is wrong unless A has low order.
        other = "reencoded_k" in flags and "low_order_A" not in flags
        yield (A, M, sig, not odd, False if odd else reduced if same else None,
               reduced and all(x == extra for x in odd) and not other)

def cctv_ed25519(path):
    r = lambda ok: "1" if ok else "fail"
    for A, M, sig, multiplied, plain, code in cctv(path):
        if plain is None:
            yield f"Ed25519-multiplied 0 x x{A} x{M} x{sig} => {r(multiplied)}"
        else:
            yield f"Ed25519-verify 0 x x{A} x{M} x{sig} => {r(multiplied)} {r(plain)}"
        yield f"6-verify x{A} x{M} x{sig} => {r(code)}"

FORMATS = {"cctv-ed25519": cctv_ed25519, "wycheproof-eddsa": wycheproof_eddsa, "acvp-eddsa": acvp_eddsa,
           "sign-input": sign_input}
