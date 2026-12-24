from Rfc5116 import acvp_gcm, cavp_gcm
from Sp80038c import RECORDS

def gcm(records):
    """With a nonce of 96 bits, c = 32 and a single section, GCM-ACPKM is GCM."""
    for k, t, n, p, a, c, valid in records:
        if len(n) == 24:
            head, cut = f"1 128 x{k} {128 * (len(c) // 32 + 1)} 1 32 {8 * t} x{n}", len(c) - 2 * t
            if valid:
                yield f"GCM-ACPKM-Encrypt {head} x{p} x{a} => x{c}"
            yield f"GCM-ACPKM-Decrypt {head} x{a} x{c[:cut]} x{c[cut:]} => {'x' + p if valid else 'fail'}"

FORMATS = {"cavp-acpkm": lambda p: gcm(cavp_gcm(p)), "acvp-acpkm": lambda p: gcm(acvp_gcm(p)),
           "wycheproof-acpkm": lambda p: gcm(RECORDS["wycheproof"](p))}
