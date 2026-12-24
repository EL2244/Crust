from Rfc5480 import tests

def wycheproof_xdh_asn(path):
    for _, t in tests(path):
        yield f"shared x{t['private']} x{t['public']} => " + ("fail" if t["result"] == "invalid" else "x" + t["shared"])

def wycheproof_eddsa_spki(path):
    for x, key in {g["publicKeyDer"]: g["publicKey"]["pk"] for g, _ in tests(path)}.items():
        yield f"public x{x} => x{x[8:18]} x{key} 1"

FORMATS = {"wycheproof-xdh-asn": wycheproof_xdh_asn, "wycheproof-eddsa-spki": wycheproof_eddsa_spki}
