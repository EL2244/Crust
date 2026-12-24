"""The published vectors for HKDF in which IKM is as long as the output of the hash function, as G(L) is. The salt
stands for H(Sig(sk, tag1)) and info for tag2."""
from Fips180 import wycheproof_hkdf

def wrapper(path):
    L = {"1": 20, "256": 32, "384": 48, "512": 64}
    for line in wycheproof_hkdf(path):
        op, salt, IKM, info, n, _, out = line.split()
        if len(IKM) // 2 == L[op[9:]] and salt != "x":
            out = out if int(n) - len(info) // 2 <= L[op[9:]] else -1
            yield from (f"{f}{op[4:]} {salt} x x {IKM} {info} {n} => {out}" for f in ("wrapper", "TLS"))

FORMATS = {"wycheproof-hkdf-wrapper": wrapper}
