import json

def wycheproof(path):
    """EdDSA signatures are verified as those of 6.1 and 6.3."""
    for g in json.load(open(path))["testGroups"]:
        suite = {"edwards25519": 1, "edwards448": 3}[g["publicKey"]["curve"]]
        for t in g["tests"]:
            yield f"verify {suite} x{g['publicKey']['pk']} x{t['msg']} x{t['sig']} => b{int(t['result'] == 'valid')}"

FORMATS = {"second-frost-wycheproof": wycheproof}
