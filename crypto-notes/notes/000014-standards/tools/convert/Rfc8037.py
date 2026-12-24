import json
from Rfc7515 import b64, unb64, x
from Rfc7518 import agreement, cases, public

# The receivers' private keys, from RFC 7748, 6.1 and 6.2.
SECRET = {"A.6": "5dab087e624a8a4b79e17f8b83800ee66f3bb1292618b6fd1c2f8b27ff88e0eb",
          "A.7": "1c306a7ac2a0e2e0990b294470cba339e6453772b075811d8fad0d1d6927c120bb5ee8972b0d3e21374c9c921b09d1b0366f10b65173992d"}

def appendix(path):
    v = json.load(open(path))
    octets = lambda s: [bytes.fromhex(h) for h in v[s]["octets"]]
    private, key = json.loads(v["A.1"]["text"][0]), v["A.2"]["text"][0]
    yield f"OKP.Private {x(private)} => {x({**public(private), 'd': private['d']})}"
    yield f"BASE64URL.decode {x(private['d'])} => {x(octets('A.1')[0])}\nBASE64URL.decode {x(private['x'])} => {x(octets('A.1')[1])}"
    yield f"OKP.Public {x(key)} => {x(key)}\nOKP.Public {x(private)} => fail\nOKP.Private {x(key)} => fail"
    yield f"thumbprint {x(key)} => {x(*v['A.3']['text'])}"
    yield f"thumbprint {x(private)} => {x(*v['A.3']['text'])}"
    yield f"BASE64URL {x(*octets('A.3'))} => {x(v['A.3']['text'][1])}"
    header, payload, _, _, message, signature, jws = v["A.4"]["text"]
    yield f"JWS_Signing_Input {x(header, payload)} => {x(message)}"
    yield f"EdDSA.sign {x(private, 'EdDSA', message)} => {x(*octets('A.4'))}"
    yield f"EdDSA.create {x(private, header, payload)} => {x(jws)}"
    for e in 0, 1:
        yield f"EdDSA.validateCompact {x(e, key, v['A.5']['text'][1])} => {x(payload)} b1"
    for s in "A.6", "A.7":
        (key, epk, header), (_, ephemeral, _, Z, Z2) = v[s]["text"], octets(s)
        yield f"ephemeralPublic {x(key, ephemeral)} => {x(epk)}"
        yield f"producer.Z {x(1, key, ephemeral, json.loads(header)['epk'])} => {x(Z)}"
        yield f"recipient.Z {x({**json.loads(key), 'd': b64(bytes.fromhex(SECRET[s]))}, epk)} => {x(Z2)}"

def xdh(path):
    yield from agreement("recipient.Z")(path)
    for _, t in cases(path):
        if "ZeroSharedSecret" in t["flags"]:
            yield f"recipient.Z.checked {x(t['private'], t['public'])} => fail"

def eddsa(path):
    for g, t in cases(path):
        yield f"EdDSA.validate 0 {x(g['publicKeyJwk'], 'EdDSA')} x{t['msg']} x{t['sig']} => {int(t['result'] == 'valid')}"

def signed(path):
    for key, jws in json.load(open(path)):
        header, payload, _ = map(unb64, jws.split("."))
        yield f"EdDSA.create {x(key, header, payload)} => {x(jws)}\nEdDSA.validateCompact {x(1, public(key), jws)} => {x(payload)} b1"

FORMATS = {"rfc8037": appendix, "wycheproof-xdh-jwk": xdh, "wycheproof-eddsa-jwk": eddsa,
           "jws-okp": signed}
