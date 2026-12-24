from Rfc5297 import aead, records, rooterberg

def rooterberg_ocb(path):
    for t in rooterberg(path):
        args, c = f"x{t['key']} {4 * len(t['tag'])} x{t['iv']} x{t['aad']}", t["ct"] + t["tag"]
        if t["valid"]:
            yield f"OCB-ENCRYPT {args} x{t['msg']} => x{c}"
        yield f"OCB-DECRYPT {args} x{c} => {'x' + t['msg'] if t['valid'] else 'fail'}"

FORMATS = {"rooterberg-ocb": rooterberg_ocb, "openssl-ocb": lambda p: (l for r in records(p) for l in aead(
    20, r["Key"], r["Nonce"], r["Plaintext"], r["AAD"], r["Ciphertext"]))}
