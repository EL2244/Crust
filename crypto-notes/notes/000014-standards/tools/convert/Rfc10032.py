import json, re

def appendix(path):
    """Appendix A. Each heading starts a record, and the heading above it names the variant."""
    for part in re.split(r"^(?=A\.\d)", open(path).read(), flags=re.M)[1:]:
        title, body = part.split("\n", 1)
        if m := re.search(r"-(128|256)(?:L|X(\d))?", title):
            v = f"{m[1]} {m[2] or 0}"
        before, after = (re.split(r"After .*:", body) + [""])[:2]
        f, state = ({k: "x" + "".join(x.split()) for k, x in re.findall(r"^ +([\w\[,\]]+) *:((?: *[0-9a-f]+\n)*)", s, re.M)}
                    for s in (before, after))
        if "rk" in f:
            yield f"aegis-AESRound {f['in']} {f['rk']} => {f['out']}"
        elif "S0" in f:
            yield " ".join(["aegis-Update", v, *(f[k] for k in sorted(f)), "=>", *state.values()])
        elif state:
            yield " ".join(["aegis-ctx", v[4:], "=>", *(x for k, x in f.items() if k.startswith("ctx"))])
            yield " ".join(["aegis-Init", v, f["key"], f["nonce"], "=>", *state.values()])
        for t in "128", "256":
            if "ct" in f:
                if "msg" in f:
                    yield f"aegis-Encrypt {v} {t} {f['msg']} {f['ad']} {f['key']} {f['nonce']} => {f['ct']} {f['tag' + t]}"
                yield f"aegis-Decrypt {v} {t} {f['ct']} {f['tag' + t]} {f['ad']} {f['key']} {f['nonce']} => {f.get('msg', 'fail')}"
            for op, k in ("Mac", "tag" + t), ("tags", "tags" + t):
                if "data" in f and k in f:
                    yield f"aegis-{op} {v} {t} {f['data']} {f['key']} {f['nonce']} => {f[k]}"

def wycheproof(path):
    file = json.load(open(path))
    id = {"AEGIS128L": 32, "AEGIS256": 33}[file["algorithm"]]
    for g in file["testGroups"]:
        for t in g["tests"]:
            head, valid = f"{id + 100 * (g['tagSize'] == 256)} x{t['key']} x{t['iv']}", t["result"] == "valid"
            if valid:
                yield f"aead-encrypt {head} x{t['msg']} x{t['aad']} => x{t['ct']}{t['tag']}"
            yield f"aead-decrypt {head} x{t['aad']} x{t['ct']}{t['tag']} => {'x' + t['msg'] if valid else 'fail'}"

def libsodium(path, prefix="aegis-"):
    v = "128 0 256" if "128" in path else "256 0 256"
    for t in json.load(open(path)):
        rest = f"x{t['ad']} x{t['key']} x{t['nonce']}"
        yield f"{prefix}Encrypt {v} x{t['message']} {rest} => x{t['ciphertext']} x{t['mac']}"
        yield f"{prefix}Decrypt {v} x{t['ciphertext']} x{t['mac']} {rest} => x{t['message']}"

FORMATS = {"libsodium-aegis": libsodium, "rfc10032": appendix, "wycheproof-aegis": wycheproof}
