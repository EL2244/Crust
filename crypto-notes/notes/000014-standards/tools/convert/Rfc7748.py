import json

def wycheproof_xdh(path):
    """A shared secret of zeros is the result of the function and a refusal of the party that checks for it."""
    for group in json.load(open(path))["testGroups"]:
        op = {"curve25519": "X25519", "curve448": "X448"}[group["curve"]]
        for t in group["tests"]:
            if t["result"] != "invalid":
                yield f"{op} x{t['private']} x{t['public']} => x{t['shared']}"
            refused = t["result"] == "invalid" or int(t["shared"], 16) == 0
            yield f"{op}-shared x{t['private']} x{t['public']} => {'fail' if refused else 'x' + t['shared']}"

FORMATS = {"wycheproof-xdh": wycheproof_xdh}
