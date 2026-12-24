# Vectors for RFC 9861

| Files | Origin |
|---|---|
| `section5.txt` | Section 5 of the RFC. Each vector runs on the definitions of sections 2 and 3, and all but the eight with inputs of over a megabyte also on those of Appendix A. Those of them with the default `D` or `C` run again with the argument left out, and as k12-256 and k12-512, and the short ones through the values of Table 3 |
| `text.vec` | The examples in 1.1 and 3.3, vectors of section 5 read as the MAC of section 4, and values next to those of Table 3 and of section 7 |
| `../Fips202/examples/sha3-256_msg30.txt` | The intermediate values of NIST's example, for the parts of a round in A.1 |
| `noble.vec` | Computed by `noble/` with the JavaScript package @noble/hashes 2.4.0: the last 1 to 12 rounds, lengths at the ends of blocks and chunks, refused domain separation bytes, HopMAC |
| `pycryptodome.vec` | `tools/random/Rfc9861.py 9861 12 \| grep -E '^(A\.)?(KT\|Turbo)'` with PyCryptodome 4.6.0: random inputs, and rates other than 168 and 136 bytes |
| `noble-hashes/` | The cases for KT128 in `test/vectors/sha3-addons.json.gz` of noble-hashes at commit 494876cb25c9 |
| `vdaf/` | `test_vec/XofTurboShake128.json` of the VDAF draft, cfrg/draft-irtf-cfrg-vdaf at commit e1d1e1c3854a |

The RFC has no vector for HopMAC, and none in which the domain separation byte ends a block, in any call of TurboSHAKE.

Terms of the sources: the documents cited (their own terms); noble-hashes (MIT); draft-irtf-cfrg-vdaf (IETF Trust, BCP 78).
