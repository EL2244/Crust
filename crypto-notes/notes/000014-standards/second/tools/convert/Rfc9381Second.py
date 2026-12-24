import json

def ark(path):
    """The salt is the public key unless it is given. Proofs with additional data are left out."""
    for v in json.load(open(path)):
        salt = v.get("salt", v["pk"])
        yield f"point 1 x{salt} x{v['alpha']} => x{v['h']}"
        if not v["ad"]:
            op = "whole 1" if salt == v["pk"] else f"salted 1 x{salt}"
            yield f"{op} x{v['sk']} x{v['alpha']} => x{v['gamma']}{v['proof_c']}{v['proof_s']} x{v['beta']} x{v['beta']}"

FORMATS = {"rfc9381-second-ark": ark}
