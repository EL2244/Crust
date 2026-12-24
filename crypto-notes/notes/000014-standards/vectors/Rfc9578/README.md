# Vectors for RFC 9578

| Files | Origin |
|---|---|
| `appendix.txt` | Appendix A of the RFC |
| `text.vec` | Both sides of the conditions in section 4, in Table 2 and on names in RFC 9577, and the entries of section 8 |
| `token-key.txt` | The example in section 4 of the RFC |
| `structures.txt` | Vectors 1 to 5 in Appendix A.1 of RFC 9577 |
| `noble.vec` | Issuance of a token of type 0x0001, and changed messages, computed by `noble/` with the VOPRF of the npm package @noble/curves 2.4.0 |
| `privacypass/` | Files from `tests/kat_vectors` of raphaelrobert/privacypass at commit 2aa62401c633, made by that Rust library, by pat-go and by privacypass-ts. Of the batches, which a later draft defines, the requests, responses and tokens of types 0x0001 and 0x0002 are taken one by one, without the proofs that cover a whole batch |

Terms of the sources: the documents cited (their own terms); raphaelrobert/privacypass (MIT).
