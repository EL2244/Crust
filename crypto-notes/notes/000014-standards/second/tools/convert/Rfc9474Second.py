import json
from Crypto.PublicKey import RSA
from Rfc9578 import single

def wycheproof(path):
    """RSASSA-PSS with SHA-384 and a salt of 48 bytes is the verification of RSABSSA-SHA384-PSS-Deterministic."""
    name = b"RSABSSA-SHA384-PSS-Deterministic".hex()
    for g in json.load(open(path))["testGroups"]:
        n, e = (int(g["publicKey"][k], 16) for k in ("modulus", "publicExponent"))
        for t in g["tests"]:
            yield f"accept x{name} {n} {e} x{t['msg']} x{t['sig']} => {'x' + t['msg'] if t['result'] == 'valid' else 'fail'}"

def tokens(path):
    """The blind signatures in tokens of type 2 of RFC 9578."""
    name = b"RSABSSA-SHA384-PSS-Deterministic".hex()
    for v in single(path):
        if "salt" in v:
            K, r = RSA.import_key(bytes.fromhex(v["skI"])), int(v["blind"], 16)
            msg, blinded, response, inv = v["token"][:196], v["token_request"][6:], v["token_response"], pow(r, -1, K.n)
            yield f"blind x{name} {K.n} {K.e} x{msg} x{v['salt']} {r} => x{blinded} {inv}"
            yield f"blindSign {K.n} {K.e} {K.n} {K.d} x{blinded} => x{response}"
            yield f"finalize x{name} {K.n} {K.e} x{msg} x{response} {inv} => x{v['token'][196:]}"

FORMATS = {"second-blind-rsa-tokens": tokens, "second-blind-rsa-wycheproof": wycheproof}
