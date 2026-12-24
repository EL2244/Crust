import json

OIDS = {"secp224r1": "06052b81040021", "secp256r1": "06082a8648ce3d030107", "secp384r1": "06052b81040022",
        "secp521r1": "06052b81040023", "sect283k1": "06052b81040010", "sect283r1": "06052b81040011",
        "sect409k1": "06052b81040024", "sect409r1": "06052b81040025", "sect571k1": "06052b81040026",
        "sect571r1": "06052b81040027"}
# Acceptable cases that RFC 5480, DER or full validation refuse.
REFUSED = {"InvalidAsn", "UnnamedCurve", "LowOrderPublic"}

def tests(path):
    yield from ((g, t) for g in json.load(open(path))["testGroups"] for t in g["tests"])

def wycheproof_spki(path):
    for g, t in tests(path):
        refused = t["result"] == "invalid" or REFUSED & set(t["flags"])
        yield f"ecdh x{OIDS[g['curve']]} {int(t['private'], 16)} x{t['public']} => " + ("fail" if refused else "x" + t["shared"])

def wycheproof_sig_value(path):
    """Signatures that are valid, or refused for their encoding."""
    for g, t in tests(path):
        x = bytes.fromhex(t["sig"])
        if t["result"] == "valid":
            x = x[2 + (x[1] > 127):]
            yield f"sig-value x{t['sig']} => {int.from_bytes(x[2:2 + x[1]])} {int.from_bytes(x[4 + x[1]:])}"
        elif {"BerEncodedSignature", "InvalidEncoding", "InvalidTypesInSignature"} & set(t["flags"]):
            yield f"sig-value x{t['sig']} => fail"

FORMATS = {"wycheproof-spki": wycheproof_spki, "wycheproof-sig-value": wycheproof_sig_value}
