# Vectors for SP 800-56A

| Files | Origin |
|---|---|
| `acvp/` | `internalProjection.json` for KAS-ECC, KAS-FFC, KAS-KC and safePrimes from NIST's ACVP-Server, commit c719d09ba78c |
| `cavp/` | NIST's CAVP files for dhStatic and the static unified model, and the examples of RFC 5114, from the Python package cryptography_vectors 50.0.2 |
| `../Sec1/` | The files for ECDH |
| `bouncycastle-*.vec` | The output of `outside/Agreement.java` with Bouncy Castle 1.87 |
| `text.vec` | The examples and tables of the text, and values next to their bounds |

The files for earlier revisions use curves, parameter sizes and a test message that Revision 3 does not have. They run on the same schemes, with full validation where partial validation is not allowed.

Terms of the sources: the documents cited (their own terms); ACVP-Server (NIST); Wycheproof ([Apache-2.0](../LICENSE.wycheproof)); CAVP (NIST); cryptography_vectors (Apache-2.0 OR BSD-3-Clause).
