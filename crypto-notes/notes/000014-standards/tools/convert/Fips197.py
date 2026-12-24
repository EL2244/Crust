from common import rsp

def cavp_aes(path):
    """Each record in both directions, and through both inverse ciphers."""
    for r in rsp(path):
        k, p, c = r["KEY"], r["PLAINTEXT"], r["CIPHERTEXT"]
        yield f"AES-{4 * len(k)} x{k} x{p} => x{c}"
        yield from (f"{op}AES-{4 * len(k)} x{k} x{c} => x{p}" for op in ("INV", "EQINV"))

FORMATS = {"cavp-aes": cavp_aes}
