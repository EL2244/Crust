import json

def fields(config):
    """A configuration for a KEM with keys of 32 bytes, as in Figure 2."""
    n = lambda a, b: int(config[2 * a:2 * b], 16)
    return f"{n(0, 1)} {n(1, 3)} x{config[6:70]} {n(35, 37) // 4} " + " ".join(str(n(i, i + 2)) for i in range(37, len(config) // 2, 2))

def quiche(path):
    v = json.load(open(path))
    k = v["keys"]
    suite = f"{k['kem']} 0 {k['kdf']} {k['aead']} x{k['skR']}"
    yield f"pk {k['kem']} x{k['skR']} => x{k['pkR']}"
    yield f"pk {k['kem']} x{k['skE']} => x{k['enc']}"
    for e in v["exchanges"]:
        config = f"{e['key_id']:02x}{k['kem']:04x}{k['pkR']}0004{k['kdf']:04x}{k['aead']:04x}"
        message = f"message {suite} x{config} x{e['request']} x{k['skE']}"
        if "ct" in e:
            enc_request = f"{e['key_id']:02x}{k['kem']:04x}{k['kdf']:04x}{k['aead']:04x}{k['enc']}{e['ct']}"
            yield f"{message} 0 => x{enc_request}"
            yield f"observe {suite} x{enc_request} x{e['enc_response']} => x{e['request']} x{e['response']}"
            yield f"{message} 1 x{e['response']} x{e['enc_response'][:64]} => x{e['enc_response']}"
        else:
            yield f"{message} 1 x{e['response']} x{e['nonce']} => x{e['nonce']}{e['response_ct']}"
    for r in v["requests"]:
        aead = r.get("aead", k["aead"])
        key = f"{r['key_id']} x{k['skR']} 1 {k['kdf']} {aead}"
        result = f"x{b'HPKE'.hex()}{k['kem']:04x}{k['kdf']:04x}{aead:04x} x{r['request']}" if r["request"] else "fail"
        yield f"decapsulateRequest-message {k['kem']} 0 {key} {k['kem']} {key} x{r['enc_request']} => {result}"
    for c in v["configurations"]:
        assert fields(c["config"]).startswith(f"{c['key_id']} {c['kem']} x{c['public_key']} ")
        yield f"KeyConfig.decode 32 x{c['config']} => {fields(c['config'])}"
        yield f"KeyConfig.encode 32 {fields(c['config'])} => x{c['config']}"
    for c in v["collections"]:
        X, configs = c["keys"], []
        while X:
            end = 4 + 2 * int(X[:4], 16)
            configs, X = configs + [X[4:end]], X[end:]
        yield f"unprefixed x{c['keys']} => {len(configs)} " + " ".join("x" + x for x in configs)
        kept = [x for x in configs if int(x[:2], 16) in c["key_ids"]]
        yield f"decodeKeys x{c['keys']} => {len(c['key_ids'])} " + " ".join(map(fields, kept))

FORMATS = {"quiche": quiche}
