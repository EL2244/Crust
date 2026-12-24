#!/usr/bin/env python3
"""Rfc3526.py SEED COUNT: the groups as the openssl command names them."""
import subprocess, types
from Crypto.IO import PEM
from Crypto.Util.asn1 import DerSequence

def group(name):
    pem = subprocess.run(["openssl", "genpkey", "-genparam", "-algorithm", "DH", "-pkeyopt", f"group:{name}"],
                         capture_output=True, check=True).stdout
    p, g = DerSequence().decode(PEM.decode(pem.decode())[0])[:2]
    return types.SimpleNamespace(p=p, g=g)

if __name__ == "__main__":
    for id, bits in (5, 1536), (14, 2048), (15, 3072), (16, 4096), (17, 6144), (18, 8192):
        G = group(f"modp_{bits}")
        print(f"group {id} => {bits} {G.p} {G.g}")
