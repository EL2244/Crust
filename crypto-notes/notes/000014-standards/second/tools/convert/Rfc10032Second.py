import json
from Rfc10032 import libsodium

def wycheproof(path):
    data = json.load(open(path))
    family = data["algorithm"][5:8]
    for g in data["testGroups"]:
        for t in g["tests"]:
            X, rest = f"{family} 0 {g['tagSize']}", f"x{t['aad']} x{t['key']} x{t['iv']}"
            if t["result"] == "valid":
                yield f"second.Encrypt {X} x{t['msg']} {rest} => x{t['ct']} x{t['tag']}"
            yield f"second.Decrypt {X} x{t['ct']} x{t['tag']} {rest} => {'x' + t['msg'] if t['result'] == 'valid' else 'fail'}"

FORMATS = {"libsodium-aegis-second": lambda path: libsodium(path, "second."), "wycheproof-aegis-second": wycheproof}
