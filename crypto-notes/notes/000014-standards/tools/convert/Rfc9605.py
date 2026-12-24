import json, re

def appendix(path):
    """Appendix C, and A.2 of RFC 10079. The intermediate values of C.3 are checked by the operations that give or take them."""
    for record in re.sub(r"\n +", "", open(path).read()).split("\n\n"):
        v = dict(re.findall(r"^(\w+): (\w+)$", record, re.M))
        x = lambda *names: " ".join(str(int(v[n], 16)) if v[n][:2] == "0x" else "x" + v[n] for n in names)
        if "header" in v:
            yield f"encode_sframe_header {x('ctr', 'kid')} => {x('header')}"
            yield f"parse_ciphertext {x('header')} => {x('kid', 'ctr', 'header')} x"
        elif "enc_key" in v:
            yield f"derive_subkeys {x('cipher_suite')} 16 {x('key')} => {x('enc_key', 'auth_key')}"
            yield f"AEAD.Encrypt {x('cipher_suite', 'key', 'nonce', 'aad', 'pt')} => {x('ct')}"
            yield f"AEAD.Decrypt {x('cipher_suite', 'key', 'nonce', 'aad', 'ct')} => {x('pt')}"
        elif v:
            H, header = "SHA-512" if v["cipher_suite"] >= "0x0005" else "SHA-256", len(v["aad"]) - len(v["metadata"])
            yield f"HKDF-Extract-{H} x {x('base_key')} => {x('sframe_secret')}"
            for s in "sframe_key", "sframe_salt":
                yield f"HKDF-Expand-{H} {x('sframe_secret', s + '_label')} {len(v[s]) // 2} => {x(s)}"
            yield f"derive_key_salt {x('cipher_suite', 'kid', 'base_key')} => {x('sframe_key', 'sframe_salt')}"
            yield f"AEAD.Encrypt {x('cipher_suite', 'sframe_key', 'nonce', 'aad', 'pt')} => x{v['ct'][header:]}"
            store = x("cipher_suite", "kid", "sframe_key", "sframe_salt")
            yield f"encrypt {store} {x('ctr', 'kid', 'metadata', 'pt')} => {x('ct')}"
            yield f"decrypt {store} {x('metadata', 'ct')} => {x('pt')}"
            client = f"{x('cipher_suite')} 1 {x('kid', 'base_key')}"
            yield f"Client.encrypt {client} {x('ctr', 'kid', 'metadata', 'pt')} => {x('ct')}"
            yield f"Client.decrypt {client} fail {x('metadata', 'ct')} => {x('pt')}"

def larger(path):
    """Cipher suites 6 to 8, which were registered later: the construction of 4.5.1 with AES-256 and SHA-512."""
    for v in json.load(open(path))["sframe"]:
        if Nt := {6: 10, 7: 8, 8: 4}.get(v["cipher_suite"]):
            x, header = lambda *names: " ".join("x" + v[n] for n in names), len(v["aad"]) - len(v["metadata"])
            ct = "x" + v["ct"][header:]
            yield f"parse_ciphertext {x('ct')} => {v['kid']} {v['ctr']} x{v['ct'][:header]} {ct}"
            yield f"HKDF-Extract-SHA-512 x {x('base_key')} => {x('sframe_secret')}"
            for s in "sframe_key", "sframe_salt":
                yield f"HKDF-Expand-SHA-512 {x('sframe_secret', s + '_label')} {len(v[s]) // 2} => {x(s)}"
            yield f"Compound {2 ** 125} {Nt} {x('sframe_key', 'nonce', 'aad', 'pt')} {ct} => {ct} {x('pt')}"

FORMATS = {"rfc9605": appendix, "rfc9605-json": larger}
