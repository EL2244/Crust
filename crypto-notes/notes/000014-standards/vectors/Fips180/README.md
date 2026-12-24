# Vectors for FIPS 180-4

| Files | Origin |
|---|---|
| `cavp/` | NIST's CAVP vectors for byte-oriented SHA-1 and SHA-2, as redistributed by the Python package cryptography_vectors 50.0.2 |
| `acvp/` | NIST's ACVP-Server, commit c719d09ba78c: messages of any number of bits and Monte Carlo tests. The messages of 1 to 8 GiB are not run. |
| `rfc6234.vec`, `million.txt` | The tests in section 8.5 of RFC 6234: fifteen messages that end within a byte, and a million times “a” |
| `text.vec` | The examples in the standard |
| `perl.vec` | `tools/random/Fips180.py 180 30 \| grep ^SHA \| grep -vE 'schedule\|f-K'` with Digest::SHA 6.04: any number of bits, single blocks from any hash value, SHA-512/t |

No outside source here gives SHA-512/t for t other than 224 and 256. For those vectors Digest::SHA computes SHA-512 from the initial value that the script gives it.

Terms of the sources: the documents cited (their own terms); ACVP-Server (NIST); CAVP (NIST); cryptography_vectors (Apache-2.0 OR BSD-3-Clause).
