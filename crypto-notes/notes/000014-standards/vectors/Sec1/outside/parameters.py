#!/usr/bin/env python3
"""Usage: ./parameters.py > ../parameters.vec (OpenSSL 3.0.13 and PyCryptodome 4.6.0)
The parameters of the larger binary curves of SEC 2 as the program openssl has them, each at its security level."""
import subprocess
from Crypto.Util.asn1 import DerOctetString, DerSequence
parts, octets = lambda X: DerSequence().decode(X), lambda X: DerOctetString().decode(X).payload
for t, m in (112, 233), (128, 283), (192, 409), (256, 571):
    for kind in "k1", "r1":
        _, field, curve, G, n, h = parts(subprocess.run(
            f"openssl ecparam -name sect{m}{kind} -param_enc explicit -outform DER".split(), capture_output=True, check=True).stdout)
        k = parts(parts(field)[1])[2]  # the middle exponent of a trinomial, or the three of a pentanomial
        f = sum(2 ** e for e in [m, 0, *([k] if isinstance(k, int) else parts(k))])
        a, b, G = octets(parts(curve)[0]), octets(parts(curve)[1]), octets(G)[1:]
        print("validate-binary 0", t, m, f, *map(int.from_bytes, (a, b, G[:len(G) // 2], G[len(G) // 2:])), n, h, "=> 1")
