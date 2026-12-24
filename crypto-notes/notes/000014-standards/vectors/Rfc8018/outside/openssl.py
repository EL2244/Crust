#!/usr/bin/env python3
"""Usage: ./openssl.py > ../openssl.vec (OpenSSL 3.0.13)
Object identifiers as the program openssl encodes them. Those that it has no name for are given in numbers."""
import subprocess
NAMES = """rsadsi pkcs pkcs5 1.2.840.113549.2 1.2.840.113549.3 2.16.840.1.101.3.4 1.3.14 2.16.840.1.101.3.4.1
PBKDF2 PBES2 PBMAC1 PBE-MD2-DES PBE-MD2-RC2-64 PBE-MD5-DES PBE-MD5-RC2-64 PBE-SHA1-DES PBE-SHA1-RC2-64 hmacWithSHA1
hmacWithSHA224 hmacWithSHA256 hmacWithSHA384 hmacWithSHA512 hmacWithSHA512-224 hmacWithSHA512-256
DES-CBC DES-EDE3-CBC RC2-CBC 1.2.840.113549.3.9 AES-128-CBC AES-192-CBC AES-256-CBC"""
oid = lambda name: subprocess.run(["openssl", "asn1parse", "-genstr", "OID:" + name, "-noout", "-out", "-"],
                                  capture_output=True, check=True).stdout
print("# By OpenSSL's names, but for five arcs and rc5-CBC-PAD, which are written from the text.")
print("identifiers =>", *("x" + oid(name).hex() for name in NAMES.split()))
