# Vectors for RFC 9474

| Files | Origin |
|---|---|
| `appendix.txt` | Appendix A of the RFC |
| `text.vec` | Both sides of the conditions in 4.2, 5, 6.2 and 7 |
| `circl.vec` | Runs of the protocol with moduli of 1024, 1025, 1031 and 2048 bits, computed by `circl/` with the Go module circl 1.6.5 |
| `../Rfc9578/privacypass/` | The signatures in tokens of type 0x0002, in the variant PSS-Deterministic. See the [vectors for RFC 9578](../Rfc9578/) |
| `../Rfc8017/wycheproof/`, `sample/` | Wycheproof's groups for RSASSA-PSS with SHA-384 and a salt of 48 or 0 bytes, for verification |

Terms of the sources: the documents cited (their own terms); Wycheproof ([Apache-2.0](../LICENSE.wycheproof)).
