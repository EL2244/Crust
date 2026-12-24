import json, os, sys
sys.path.append(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "random"))

def hybrid(path):
    """Wycheproof's vectors for ML-KEM, joined with one ECDHE exchange that the package cryptography computes."""
    from tls_second import CURVES, ec, point
    from cryptography.hazmat.primitives.asymmetric.x25519 import X25519PrivateKey
    u, v = (X25519PrivateKey.from_private_bytes(bytes([i]) * 32) for i in (1, 2))
    raw = lambda k: k.public_key().public_bytes_raw().hex()
    groups = {"X25519MLKEM768": (raw(u), raw(v), u.exchange(v.public_key()).hex())}
    for name, code in ("SecP256r1MLKEM768", 0x17), ("SecP384r1MLKEM1024", 0x18):
        u, v = (ec.derive_private_key(int.from_bytes(bytes([i]) * 32), CURVES[code]) for i in (1, 2))
        groups[name] = point(u.public_key()).hex(), point(v.public_key()).hex(), u.exchange(ec.ECDH(), v.public_key()).hex()
    for g in json.load(open(path))["testGroups"]:
        for name, (U, V, Z) in groups.items():
            if not name.endswith(g["parameterSet"][7:]):
                continue
            join = (lambda kem, dh: "x" + kem + dh) if name[0] == "X" else (lambda kem, dh: "x" + dh + kem)
            for t in g["tests"]:
                valid = t["result"] == "valid"
                if "m" in t:
                    yield f"{name}.answer {join(t['ek'], U)} x{t['m']} x{'02' * 32} => " + \
                          (f"{join(t['c'], V)} {join(t['K'], Z)}" if valid else "fail 47")
                elif len(t["seed"]) == 128 and t.get("ek"):
                    yield f"{name}.client x{t['seed']} x{'01' * 32} {join(t['c'], V)} => {join(t['ek'], U)} " + \
                          (join(t["K"], Z) if valid else "fail 47")

FORMATS = {"second-hybrid": hybrid}
