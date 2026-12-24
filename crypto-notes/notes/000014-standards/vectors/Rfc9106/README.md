# Vectors for RFC 9106

| Files | Origin |
|---|---|
| `text.vec` | Sections 1 to 5 and 7.2 to 7.4 |
| `go.vec` | `go/main.go` with golang.org/x/crypto 0.60.0: short salts, many lanes, long tags and long segments |
| `pyca/` | The Python package cryptography_vectors 50.0.2 |
| `phc/` | The designers' traces for the inputs of section 5, from P-H-C/phc-winner-argon2 at commit f57e61e19229: every block after each pass |
| `botan/` | Botan's vectors, at commit a473354ff73b: many lengths of tags, and up to 16 lanes and 10 passes. Fourteen longer cases are left out |
| `openssl/` | The refusals among OpenSSL's vectors, at commit 170c90a99158, but for those on threads and short salts |
| `recommended.txt` | The two recommended options of section 4, by `recommended.py` with the Python package cryptography 51.0.1. The first takes 3 GB of memory. |
| `limits.vec` | The ranges of the inputs and small cases of the indexing, written from the text |

Terms of the sources: the documents cited (their own terms); cryptography_vectors (Apache-2.0 OR BSD-3-Clause); Botan (BSD-2-Clause); OpenSSL (Apache-2.0); phc-winner-argon2 (CC0-1.0 OR Apache-2.0).
