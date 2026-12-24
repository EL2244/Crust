import hashlib, json, os, re

def records(path):
    for record in open(path).read().split("\n\n"):
        if v := dict(re.findall(r"^(\w+) = ?(\S*)$", record, re.M)):
            yield v

def botan(path):
    """Runs of the protocol with other points M and N, on curves that ec_groups.txt defines."""
    curves = {v["Name"]: v for v in records(os.path.join(os.path.dirname(path), "ec_groups.txt")) if "Name" in v}
    for v in records(path):
        E = {k: int(n, 0 if "x" in n else 10) for k, n in curves[v["Group"]].items() if k in ("P", "A", "B", "X", "Y", "N")}
        x = lambda *names: " ".join(str(int(v[n], 16)) if n in ("W0", "W1", "X", "Y") else "x" + v[n] for n in names)
        S = f"given {E['P']} {E['A'] % E['P']} {E['B']} {E['X']} {E['Y']} {E['N']} 1 {x('M', 'N')} {v['Hash'][4:]}"
        yield f"L-{S} {x('W1')} => {x('L')}"
        yield f"ProverInit-{S} {x('W0', 'X')} => {x('X', 'ShareP')}"
        names = x("Context", "ProverId", "VerifierId", "W0")
        yield f"Prover-{S} {names} {x('W1', 'X', 'ShareV', 'ConfirmV')} => {x('Shared', 'ShareP', 'ConfirmP')}"
        yield f"Verifier-{S} {names} {x('L', 'Y', 'ShareP', 'ConfirmP')} => {x('Shared', 'ShareV', 'ConfirmV')}"

S = "P256-SHA256-HMAC"

def matter(path):
    """The key schedule of draft 01 differs after the hash of the transcript, which it writes Ka || Ke."""
    v = json.load(open(path))
    for r in v["draft"]:
        x = lambda *names: " ".join(str(int(r[n], 16)) if n in ("w0", "w1", "x", "y") else "x" + r[n] for n in names)
        names = x("context", "prover_identity", "verifier_identity")
        yield f"L-{S} {x('w1')} => {x('L')}"
        yield f"shares-{S} {x('w0', 'w1', 'x', 'y')} => {x('X', 'Y', 'Z', 'V', 'Z', 'V')}"
        yield f"K_main-{S} {names} {x('X', 'Y', 'Z', 'V', 'w0')} => x{r['Ka']}{r['Ke']}"
    for p in v["points"]:
        if p["valid"]:
            yield f"not_in_subgroup-{S} x{p['point']} => 0"
        else:
            yield f"Verifier-{S} {names} {x('w0', 'L', 'y')} x{p['point']} x{'00' * 32} => fail"
    for r in v["verifiers"]:
        output = hashlib.pbkdf2_hmac("sha256", r["passcode"].to_bytes(4, "little"), bytes.fromhex(r["salt"]), r["iterations"], 80)
        yield f"register-{S} 40 x{output.hex()} => {int(r['verifier'][:64], 16)} x{r['verifier'][64:]}"

def matter_spake2(path):
    """What the same file gives for RFC 9382."""
    v = json.load(open(path))
    for r in v["draft"]:
        yield f"confirmationKeys-{S} x{r['Ka']} x => x{r['KcA']} x{r['KcB']}"
    for p in v["points"]:
        yield f"decode-{S} x{p['point']} => {'x' + p['point'] if p['valid'] else 'fail'}"

FORMATS = {"botan-spake2p": botan, "matter": matter, "matter-spake2": matter_spake2}
