import json, re

def appendix(path):
    """Appendix E, in which every vector has three participants, of which 1 and 3 sign."""
    for name, body in re.findall(r"FROST\((\S+), \S+\)\n(.*?)(?=^E\.|\Z)", open(path).read(), re.S | re.M):
        body = re.sub(r"//.*", "", body)
        v = {k: "x" + "".join(s.split()) for k, s in re.findall(r"^([^:\n]+): (.*?)(?=^[^:\n]+: |\Z)", body, re.S | re.M)}
        s, PK, msg, a = (v[k] for k in ("group_secret_key", "group_public_key", "message", "share_polynomial_coefficients[1]"))
        of = lambda i, *keys: " ".join(v[f"P{i} {k}"] for k in keys)
        comm = lambda i: of(i, "hiding_nonce_commitment", "binding_nonce_commitment")
        L = f"1 {comm(1)} 3 {comm(3)}"
        factors = f"1 {of(1, 'binding_factor')} 3 {of(3, 'binding_factor')}"
        n = len(PK) - 1
        R, z = v["sig"][:1 + n], "x" + v["sig"][1 + n:]
        for i in 1, 2, 3:
            yield f"{name}-evaluate {i} {s} {a} => {of(i, 'participant_share')}"
        yield f"{name}-combine 2 1 {of(1, 'participant_share')} 3 {of(3, 'participant_share')} => {s}"
        for i in 1, 3:
            nonces = of(i, "hiding_nonce", "binding_nonce")
            yield (f"{name}-commit {of(i, 'participant_share', 'hiding_nonce_randomness', 'binding_nonce_randomness')}"
                   f" => {nonces} {comm(i)}")
            yield f"{name}-H1 {of(i, 'binding_factor_input')} => {of(i, 'binding_factor')}"
            yield f"{name}-sign {i} {of(i, 'participant_share')} {PK} {nonces} {msg} {L} => {of(i, 'sig_share')}"
        yield f"{name}-factors {PK} {msg} {L} => {factors}"
        yield f"{name}-group-commitment 2 {L} {factors} => {R}"
        yield f"{name}-aggregate {PK} {msg} 2 {L} {of(1, 'sig_share')} {of(3, 'sig_share')} => {R} {z} {v['sig']}"
        yield f"{name}-prime-order-verify {msg} {v['sig']} {PK} => 1"
        if name.startswith("Ed"):
            yield f"{name}-verify {msg} {v['sig']} {PK} => 1"

SUITES = {"ed25519": "Ed25519", "ed448": "Ed448", "p256": "P-256", "ristretto255": "ristretto255", "secp256k1": "secp256k1"}

def zcash(path):
    """The folder names the ciphersuite. vss-verify with a commitment of one element checks a pair of keys."""
    name, d = SUITES[path.split("/")[-2]], json.load(open(path))
    if "elements" in d:
        yield f"{name}-element x{d['elements']['invalid_element']} => fail 0"
    elif "scalar1" in d:
        for k in 1, 2:
            yield f"{name}-element x{d[f'element{k}']} => x{d[f'element{k}']} 1"
            yield f"{name}-vss-verify 1 {k} x{d[f'element{k}']} => 1"
        s = bytes.fromhex(d["scalar1"])
        yield f"{name}-scalar x{s.hex()} => {int.from_bytes(s, 'big' if name[-1] in '61' else 'little')} x{s.hex()}"
    elif "final_output" in d:
        yield from signing(name, d)
    else:
        yield from sharing(name, d["inputs"])

def signing(name, d):
    v, one = d["inputs"], {o["identifier"]: o for o in d["round_one_outputs"]["outputs"]}
    s, PK, msg = (f"x{v[k]}" for k in ("group_secret_key", "verifying_key_key", "message"))
    share = {o["identifier"]: "x" + o["participant_share"] for o in v["participant_shares"]}
    z = {o["identifier"]: "x" + o["sig_share"] for o in d["round_two_outputs"]["outputs"]}
    of = lambda i, *keys: " ".join("x" + one[i][k] for k in keys)
    comm = lambda i: of(i, "hiding_nonce_commitment", "binding_nonce_commitment")
    L, factors = (" ".join(f"{i} {f(i)}" for i in one) for f in (comm, lambda i: of(i, "binding_factor")))
    sig = "x" + d["final_output"]["sig"]
    R, a = sig[:len(PK)], " ".join("x" + c for c in v["share_polynomial_coefficients"])
    yield f"{name}-vss-verify 1 {s} {PK} => 1"
    for i in share:
        yield f"{name}-evaluate {i} {s} {a} => {share[i]}"
    yield f"{name}-combine {d['config']['MIN_PARTICIPANTS']} {' '.join(f'{i} {share[i]}' for i in one)} => {s}"
    for i in one:
        nonces = of(i, "hiding_nonce", "binding_nonce")
        yield f"{name}-commit {share[i]} {of(i, 'hiding_nonce_randomness', 'binding_nonce_randomness')} => {nonces} {comm(i)}"
        yield f"{name}-H1 {of(i, 'binding_factor_input')} => {of(i, 'binding_factor')}"
        yield f"{name}-sign {i} {share[i]} {PK} {nonces} {msg} {L} => {z[i]}"
    yield f"{name}-factors {PK} {msg} {L} => {factors}"
    yield f"{name}-group-commitment {len(one)} {L} {factors} => {R}"
    yield f"{name}-aggregate {PK} {msg} {len(one)} {L} {' '.join(z[i] for i in one)} => {R} x{sig[len(PK):]} {sig}"
    yield f"{name}-prime-order-verify {msg} {sig} {PK} => 1"
    if name.startswith("Ed"):
        yield f"{name}-verify {msg} {sig} {PK} => 1"

def sharing(name, v):
    """Each of three participants shares a secret as in Appendix C. A share fails under another identifier."""
    for i in "123":
        yield f"{name}-vss-verify {i} x{v[i]['signing_share']} x{v[i]['verifying_share']} => 1"
        for j, y in v[i]["signing_shares"].items():
            C = " ".join("x" + c for c in v[j]["vss_commitments"])
            yield f"{name}-evaluate {i} x{v[j]['signing_key']} x{v[j]['coefficient']} => x{y}"
            yield f"{name}-vss-verify {i} x{y} {C} => 1"
            yield f"{name}-vss-verify {j} x{y} {C} => 0"

def cctv(path):
    """Every signature of the file satisfies the equation with the cofactor."""
    points = {}
    for v in json.load(open(path)):
        flags = v["flags"] or []
        for x, name in (v["key"], "_A"), (v["sig"][:64], "_R"):
            points[x] = any(f.endswith(name) for f in flags)
        yield f"Ed25519-verify x{v['msg'].encode().hex()} x{v['sig']} x{v['key']} => {int(not any('non_canonical' in f for f in flags))}"
    for x, refused in points.items():
        yield f"Ed25519-element x{x} => {'fail 0' if refused else f'x{x} 1'}"

FORMATS = {"rfc9591": appendix, "frost-zcash": zcash, "frost-cctv": cctv}
