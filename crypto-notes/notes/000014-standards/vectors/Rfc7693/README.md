# Vectors for RFC 7693

| Files | Origin |
|---|---|
| `text.vec` | The tables, examples and traces of the text, and the two results of the self-test in Appendix E, on strings that `appendix/run.sh` prints |
| `appendix.vec` | The C code of Appendices C and D, run by `appendix/run.sh`: G, F and counters that carry or wrap |
| `go.vec` | `go/main.go` with golang.org/x/crypto 0.60.0: digests from saved states whose counters carry or wrap |
| `pyca/` | The Python package cryptography_vectors 50.0.2 |
| `blake2/` | The designers' known answers, from BLAKE2/BLAKE2 at commit ed1974ea8343, for BLAKE2b and BLAKE2s with and without a key |
| `botan/` | Botan's vectors, at commit a473354ff73b: digests of 1 to 64 bytes |
| `openssl/` | OpenSSL's vectors, at commit 170c90a99158, with refusals of long digests. The cases with a salt or a personalization are left out |
| `million.txt` | A million times “a”, by `million.py` with Python's hashlib |
| `limits.vec` | The limits on lengths and the padding, written from the text |

Terms of the sources: the documents cited (their own terms); cryptography_vectors (Apache-2.0 OR BSD-3-Clause); Botan (BSD-2-Clause); OpenSSL (Apache-2.0); BLAKE2 (CC0-1.0).
