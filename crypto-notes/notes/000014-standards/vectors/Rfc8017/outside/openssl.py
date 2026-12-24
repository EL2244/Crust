#!/usr/bin/env python3
"""Usage: ./openssl.py > ../openssl.vec (OpenSSL 3.0.13 and PyCryptodome 4.6.0)
Object identifiers, keys, signatures and OAEP parameters from OpenSSL. A hash function is shown by the digest of the
empty string and a mask generation function by 40 octets on the empty seed, both from hashlib."""
import hashlib, os, tempfile
from Crypto.Util.asn1 import DerSequence, DerSetOf
from libcrypto import encode, generate, openssl
os.chdir(tempfile.mkdtemp())
x, parts = lambda s: "x" + s.hex(), lambda X: list(DerSequence().decode(X))

print("# Object identifiers by name")
NAMES = """pkcs1 rsaEncryption RSAES-OAEP MGF1 PSPECIFIED RSASSA-PSS MD2 RSA-MD2 MD5 RSA-MD5 SHA1 RSA-SHA1 SHA224 RSA-SHA224
SHA256 RSA-SHA256 SHA384 RSA-SHA384 SHA512 RSA-SHA512 SHA512-224 RSA-SHA512/224 SHA512-256 RSA-SHA512/256"""
print("identifiers =>", *(x(openssl(f"asn1parse -genstr OID:{name} -noout -out -")) for name in NAMES.split()))

print("# Keys with two, three and four primes")
for bits, primes in (512, 2), (1024, 3), (4096, 4):
    key = encode("PrivateKey", generate("keygen", b"RSA", rsa_keygen_bits=bits, rsa_keygen_primes=primes))
    open("key", "wb").write(key)
    version, n, e, d, *second = parts(key)
    second[5:] = [v for more in second[5:] for triplet in parts(more) for v in parts(triplet)]
    print("RSAPrivateKey", x(key), "=>", version, n, e, n, d, *second)
    print("RSASSA-PKCS1-V1_5-SIGN-sha256-SHA-256 x616263", *second, "=>", x(openssl("dgst -sha256 -sign key", b"abc")))

print("# The parameters that CMS encryption writes")
openssl("req -x509 -key key -subj /CN=a -out cert")
for H, G, L in [("sha1", "sha1", ""), ("sha256", "sha1", ""), ("sha1", "sha384", ""), ("sha1", "sha1", "0102"),
                ("sha512", "sha224", "00"), ("sha512-224", "sha512-256", ""), ("sha512-256", "sha512-224", "ff")]:
    options = ["rsa_padding_mode:oaep", "rsa_oaep_md:" + H, "rsa_mgf1_md:" + G] + ["rsa_oaep_label:" + L] * bool(L)
    info = openssl("cms -encrypt -aes128 -outform DER -recip cert -keyopt " + " -keyopt ".join(options), b"a")
    enveloped = DerSequence(explicit=0).decode(parts(info)[1])
    algorithm = parts(DerSetOf().decode(enveloped[1])[0])[2]
    mask = b"".join(hashlib.new(G, i.to_bytes(4)).digest() for i in range(2))[:40]
    print("RSAES-OAEP-params", x(parts(algorithm)[1]), "=>", x(hashlib.new(H).digest()), x(mask), "x" + L)
    print("PKCS1Algorithms", x(algorithm), "=> 1")
