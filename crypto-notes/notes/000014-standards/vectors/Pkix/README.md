# Vectors for the structures of PKIX

| Files | Origin |
|---|---|
| `limits.vec` | Limits and refusals, written from the text |
| `outside/` | The program for the vectors of Bouncy Castle in the folders of RFC 8410, RFC 9881, RFC 9909 and RFC 9935 |
| `hackathon/` | `artifacts_certs_r5.zip` of twenty providers in the IETF Hackathon's pqc-certificates, commit 950431193399, each named after its provider |
| `pkits/` | The certificates and revocation lists of NIST's PKITS with ML-DSA-44 and SLH-DSA-SHA2-128s, from the same repository |
| `pkilint/`, `zlint/` | Certificates from the tests of pkilint, commit 1e057c22e31e, and ZLint, commit 8ee844c396d3, with their verdicts on key usage and on the encoding of keys |
| `boringssl/` | `crypto/evp/test` of BoringSSL, commit 32e349419193 |

From the Hackathon's files, each certificate is verified under its issuer's key and its key usage is checked, and each private key is compared with the certificate and decapsulates the ciphertext. Signatures whose issuer has no key in the file are left out, and so are the files and extensions that `tools/convert/Pkix.py` lists.
