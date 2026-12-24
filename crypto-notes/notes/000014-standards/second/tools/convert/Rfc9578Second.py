import hashlib, re
from Rfc9578 import single

def records(path):
    for body in open(path).read().split("// Test vector")[1:]:
        body = re.sub(r"^\s*//.*$", "", body.partition("\n")[2], flags=re.M)
        yield {k: "".join(s.split()) for k, s in re.findall(r"^ *(\w+):(.*?)(?=^ *\w+:|\Z)", body, re.S | re.M)}

def private(path, records=records):
    """A.1. The random scalar of the proof (c, s) is s + c skI."""
    n = 0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973
    for v in records(path):
        x, response = lambda k: "x" + v[k], v.get("token_response")
        client = f"{x('pkI')} {x('token_challenge')} {x('nonce')} {x('blind')}"
        yield f"matches 1 {x('token_challenge')} => b1"
        yield f"private.request {client} => {x('token_request')}"
        if response:
            c, s = int(response[98:194], 16), int(response[194:], 16)
            yield f"private.respond {x('token_request')} x{(s + c * int(v['skI'], 16)) % n:096x} {x('skI')} => {x('token_response')}"
            yield f"private.finalize {client} {x('token_response')} => {x('token')}"
        yield f"private.valid {x('skI')} {x('token')} => b1"

def public(path, records=records):
    """A.2."""
    from Crypto.PublicKey import RSA
    for v in records(path):
        x, K = lambda k: "x" + v[k], RSA.import_key(bytes.fromhex(v["skI"]))
        client = f"48 {x('pkI')} {x('token_challenge')} {x('nonce')} {x('salt')} {int(v['blind'], 16)}"
        yield f"matches 2 {x('token_challenge')} => b1"
        yield f"public.key {x('pkI')} => {K.n} {K.e} b00 x{hashlib.sha256(bytes.fromhex(v['pkI'])).hexdigest()}"
        yield f"public.request {client} => {x('token_request')}"
        yield f"public.respond {x('token_request')} {x('pkI')} {K.n} {K.d} => {x('token_response')}"
        yield f"public.finalize {client} {x('token_response')} => {x('token')}"
        yield f"public.valid {x('pkI')} {x('token')} => b110"

def structures(path):
    """RFC 9577, A.1."""
    for v in records(path):
        names = "issuer_name redemption_context origin_info nonce token_key_id".split()
        yield f"input {int(v['token_type'], 16)} {' '.join('x' + v[k] for k in names)} => x{v['token_authenticator_input']}"

def json(path):
    """The files of implementations."""
    yield from private(path, lambda p: (v for v in single(p) if "salt" not in v))
    yield from public(path, lambda p: (v for v in single(p) if "salt" in v))

FORMATS = {"rfc9578-second-json": json,
           "rfc9578-second-private": private, "rfc9578-second-public": public, "rfc9578-second-structures": structures}
