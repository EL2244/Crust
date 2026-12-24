import base64, json, re
from cryptography.hazmat.primitives.serialization import load_der_public_key, load_pem_private_key

def issuance(v):
    """One issuance. The random scalar of a proof (c, s) is recovered as s + c skI. The response may be missing."""
    order = 2**384 - 0x389cb27e0bc8d220a7e5f24db74f58851313e695333ad68d
    sk, pk, challenge, nonce, blind, request, response, token = ("x" + v.get(k, "") for k in (
        "skI", "pkI", "token_challenge", "nonce", "blind", "token_request", "token_response", "token"))
    c = bytes.fromhex(v["token_challenge"])
    n = 4 + c[3]
    parts = " ".join("x" + p.hex() for p in (c[4:n], c[n + 1:n + 1 + c[n]], c[n + 3 + c[n]:]))
    yield f"TokenChallenge {challenge} {c[1]} 0 0 => {parts} {challenge}"
    yield f"Matches {challenge} {int(request[1:5], 16)} 0 0 => 1"
    token_input, key_id = token[:1 + 2 * 98], "x" + token[1 + 2 * 66:1 + 2 * 98]
    if "salt" not in v:
        yield f"VOPRF-token_key_id {pk} => {key_id}"
        yield f"VOPRF-request {pk} {challenge} {nonce} {blind} => {request} {token_input} {blind} x{request[7:]}"
        if "token_response" in v:
            r = (int(response[-96:], 16) + int(response[-192:-96], 16) * int(v["skI"], 16)) % order
            yield f"VOPRF-respond {request} {r} {sk} {pk} => {response}"
            yield f"VOPRF-finalize {pk} {token_input} {blind} x{request[7:]} {response} => {token}"
        yield f"VOPRF-verify {sk} {token} => 1"
    else:
        key = load_pem_private_key(bytes.fromhex(v["skI"]), None).private_numbers()
        n, e, r = key.public_numbers.n, key.public_numbers.e, int(v["blind"], 16)
        yield f"BlindRSA-key {pk} => {n} {e} 0 0\nBlindRSA-key {n} {e} 0 0 => {pk} {key_id}"
        yield f"BlindRSA-request-PSS {n} {e} {challenge} {nonce} x{v['salt']} {r} => {request} {token_input} {pow(r, -1, n)}"
        yield f"BlindRSA-respond {request} {n} {e} {key.d} => {response}"
        yield f"BlindRSA-finalize-PSS {n} {e} {token_input} {pow(r, -1, n)} {response} => {token}"
        yield f"BlindRSA-verify {n} {e} {token} => 1"

def appendix(path):
    """Appendix A."""
    for body in re.split(r"^// Test vector \d\n", open(path).read(), flags=re.M)[1:]:
        yield from issuance({k: "".join(s.split()) for k, s in re.findall(r"^(\w+):((?:\s*[0-9a-f]+$)+)", body, re.M)})

def single(path):
    """The issuances of types 1 and 2 in a JSON file, taken out of the batches that hold several."""
    names = {"skS": "skI", "sk_s": "skI", "pkS": "pkI", "pk_s": "pkI", "token_type": "type"}
    sizes = {"0001": (52, 145), "0002": (259, 256), "0005": (35, 96)}  # bytes in a request and in a response
    skip = lambda x: x[2 << (int(x[0], 16) >> 2):]  # a variable-length integer
    for test in json.load(open(path)):
        own = lambda v: {names.get(k, k): x for k, x in v.items() if x}
        if "issuance" in test:  # One implementation puts lengths before the members, the others mark each response.
            requests, responses = skip(test["token_request"]), skip(test["token_response"])
            for v in map(own, test["issuance"]):
                (m, n), lengths = sizes[v["type"]], requests[:4] != v["type"]
                a, b = (4, 4) if lengths else (0, 6)
                v["token_request"], requests = requests[a:a + 2 * m], requests[a + 2 * m:]
                v["token_response"], responses = responses[b:b + 2 * n], responses[b + 2 * n:]
                if v["type"] != "0005":
                    yield v
        elif "tokens" in test:  # The one proof for all elements is not of this RFC.
            head, elements = test["token_request"][:6], skip(test["token_request"][6:])
            for i, (nonce, blind, token) in enumerate(zip(test["nonces"], test["blinds"], test["tokens"])):
                v = own(test) | {"nonce": nonce, "blind": blind, "token": token}
                v["token_request"] = head + elements[98 * i:98 * (i + 1)]
                del v["token_response"]
                yield v
        else:
            yield own(test)

def token_key(path):
    """The value of "token-key" in section 4."""
    text = "".join(open(path).read().split())
    key = base64.urlsafe_b64decode(text)
    numbers = load_der_public_key(key).public_numbers()
    yield f"token-key x{key.hex()} => x{text.encode().hex()}\nBlindRSA-key x{key.hex()} => {numbers.n} {numbers.e} 0 0"

def structures(path):
    """RFC 9577, A.1."""
    for body in open(path).read().split("// Test vector")[1:]:
        body = re.sub(r"^\s*//.*$", "", body.partition("\n")[2], flags=re.M)
        v = {k: "x" + "".join(s.split()) for k, s in re.findall(r"^ *(\w+):(.*?)(?=^ *\w+:|\Z)", body, re.S | re.M)}
        fields = " ".join(v[k] for k in ("issuer_name", "redemption_context", "origin_info", "nonce", "token_key_id"))
        yield f"AuthenticatorInput {fields} {int(v['token_type'][1:], 16)} 0 32 => {v['token_authenticator_input']}"

FORMATS = {"rfc9578": appendix, "rfc9578-json": lambda path: (l for v in single(path) for l in issuance(v)),
           "rfc9578-key": token_key, "rfc9577": structures}
