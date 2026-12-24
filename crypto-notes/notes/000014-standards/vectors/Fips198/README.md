# Vectors for FIPS 198-1

| Files | Origin |
|---|---|
| `../Rfc2104/` | The published vectors for HMAC |
| `truncated.vec` | The truncated test cases of RFC 2202 and RFC 4231 |
| `text.vec` | Verification, on a test case of RFC 2202 and on lines of `limits.vec` |
| `limits.vec` | The limits on lengths and the example of Table 1, and texts that end within a byte, computed from the text by `limits.py` with Perl's Digest::SHA 6.04 |

No outside source here gives HMAC on a text or a key that ends within a byte.

Terms of the sources: the documents cited (their own terms); ACVP-Server (NIST); Wycheproof ([Apache-2.0](../LICENSE.wycheproof)).
