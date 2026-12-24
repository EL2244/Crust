# Vectors for RFC 9605

| Files | Origin |
|---|---|
| `appendixC.txt` | Appendix C of the RFC |
| `rfc10079.txt` | Appendix A.2 of RFC 10079, whose three suites are the construction of 4.5.1 with AES-256 and SHA-512 |
| `text.vec` | Tables 1 and 2, Figure 9, and values on both sides of each requirement. Derived keys are computed with Python's `hmac` |
| `sframe.vec` | Computed by `outside/sframe.rs` with the Rust crates sframe 2.1.0, hkdf 0.13.0 and sha2 0.11.3 |
| `cisco/` | `test/test-vectors.json` of cisco/sframe at commit 6a37f061f4ed. Its three vectors beyond Appendix C are those of RFC 10079 |

The RFC and the crates give no values for the ratchet of section 5.1 and the epochs of section 5.2. For them there are only those in `text.vec` and `tools/random/Rfc9605.py`, which follow the same text.

Terms of the sources: the documents cited (their own terms); cisco/sframe (BSD-2-Clause).
