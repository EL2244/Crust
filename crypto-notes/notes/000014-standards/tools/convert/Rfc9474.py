import json, re
from cryptography.hazmat.primitives.serialization import load_pem_private_key
from Rfc9578 import single

def appendix(path):
    """Appendix A. The blind r is the inverse of inv."""
    for name, body in re.findall(r"RSABSSA-SHA384-(\S+) Test Vector\n(.*?)(?=^A\.|\Z)", open(path).read(), re.S | re.M):
        v = {k: "".join(s.split()) for k, s in re.findall(r"^(\w+) =(.*?)(?=^\w+ =|\Z)", body, re.S | re.M)}
        x = lambda k: "x" + v[k]
        p, q, n, e, d, inv = (int(v[k], 16) for k in "p q n e d inv".split())
        r, random = pow(inv, -1, n), x("msg_prefix") if v["msg_prefix"] else "fail"
        yield f"Prepare-{name} {x('msg')} {random} => {x('prepared_msg')}"
        yield f"message-{name} {x('prepared_msg')} => {x('msg')}"
        yield f"encode-{name} {x('prepared_msg')} {n.bit_length() - 1} {x('salt')} => {x('encoded_msg')}"
        yield f"Blind-{name} {n} {e} {x('prepared_msg')} {x('salt')} {r} => {x('blinded_msg')} {inv}"
        yield f"BlindSign {n} {e} {x('blinded_msg')} {n} {d} => {x('blind_sig')}"
        yield f"Finalize-{name} {n} {e} {x('prepared_msg')} {x('blind_sig')} {inv} => {x('sig')}"
        yield f"Verify-{name} {n} {e} {x('prepared_msg')} {x('sig')} => 1"
        yield (f"protocol-{name} {n} {e} {x('msg')} {random} {x('salt')} {r} {p} {q} {d % (p - 1)} {d % (q - 1)} "
               f"{pow(q, -1, p)} => {x('prepared_msg')} {x('sig')}")

def tokens(path):
    """The blind signatures in tokens of type 2 of RFC 9578."""
    for v in single(path):
        if "salt" in v:
            key = load_pem_private_key(bytes.fromhex(v["skI"]), None).private_numbers()
            n, e, r = key.public_numbers.n, key.public_numbers.e, int(v["blind"], 16)
            msg, sig, blinded = v["token"][:196], v["token"][196:], v["token_request"][6:]
            yield f"Blind-PSS-Deterministic {n} {e} x{msg} x{v['salt']} {r} => x{blinded} {pow(r, -1, n)}"
            yield f"BlindSign {n} {e} x{blinded} {n} {key.d} => x{v['token_response']}"
            yield f"Finalize-PSS-Deterministic {n} {e} x{msg} x{v['token_response']} {pow(r, -1, n)} => x{sig}"
            yield f"Verify-PSS-Deterministic {n} {e} x{msg} x{sig} => 1"

def wycheproof(path):
    """The groups for RSASSA-PSS with SHA-384 and a salt of 48 or 0 bytes."""
    for g in json.load(open(path))["testGroups"]:
        if (g["sha"], g["mgfSha"]) == ("SHA-384",) * 2 and (name := {48: "PSS", 0: "PSSZERO"}.get(g["sLen"])):
            n, e = (int(g["publicKey"][k], 16) for k in ("modulus", "publicExponent"))
            for t in g["tests"]:
                yield f"Verify-{name}-Deterministic {n} {e} x{t['msg']} x{t['sig']} => {int(t['result'] == 'valid')}"

FORMATS = {"rfc9474": appendix, "rfc9474-tokens": tokens, "wycheproof-blind-rsa": wycheproof}
