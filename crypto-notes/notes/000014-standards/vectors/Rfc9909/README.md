# Vectors for RFC 9909

| Files | Origin |
|---|---|
| `text.vec` | The examples, the objects, Table 1, and the rules of section 6 on all values of the extension. The hash values that tell the parameter sets apart are from Python's hashlib |
| `bouncycastle.vec`, `bouncycastle/`, `sign/` | Keys and deterministic signatures, computed by `../Pkix/outside/Keys.java` with Bouncy Castle 1.87 |
| `limits.vec` | Limits and refusals, written from the text |
| `../Pkix/hackathon/`, `../Pkix/pkits/`, `../Pkix/pkilint/`, `../Pkix/boringssl/` | See [the README there](../Pkix/README.md) |

Terms of the sources: the documents cited (their own terms); BoringSSL (Apache-2.0); pqc-certificates (IETF Trust, BCP 78).
