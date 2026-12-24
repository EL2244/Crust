"""The published vectors for HMAC as vectors for method 3 of 6.3, with the text cut into keys and data."""
from Fips180 import acvp_hmac, rfc_hmac

def extraction(lines):
    for i, line in enumerate(lines):
        op, salt, _, text, _, t, _, mac = line.split()
        a, b = 1 + (len(text) - 1) // 6 * 2, 1 + (len(text) - 1) // 4 * 2
        yield f"extraction{op[3:]} {salt} {t} {1 + i % 3} {text[:a]} x{text[a:b]} x{text[b:]} => {mac}"

FORMATS = {"rfc-hmac-extraction": lambda p: extraction(rfc_hmac(p, True)),
           "acvp-hmac-extraction": lambda p: extraction(acvp_hmac(p, True))}
