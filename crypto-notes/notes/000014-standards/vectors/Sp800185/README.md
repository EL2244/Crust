# Vectors for SP 800-185

| Files | Origin |
|---|---|
| `acvp/` | NIST's ACVP vectors, from ACVP-Server at commit c719d09ba78c |
| `wycheproof/` | Wycheproof's vectors for KMAC, at commit 3fa63dd0344a |
| `botan/`, `openssl/` | The vectors for cSHAKE and KMAC of Botan, at commit a473354ff73b, and for KMAC of OpenSSL, at commit 170c90a99158. OpenSSL's own limits on lengths are left out |
| `rooterberg/` | Rooterberg's vectors for KMAC with a customization string, at commit d446fbab802c, not sampled here |
| `examples.vec` | NIST's examples: those for TupleHash, TupleHashXOF and ParallelHashXOF from the text of the samples, and the others as the tests of the Rust crate tiny-keccak 2.0.2 give them |
| `noble.vec` | Computed by `noble/` with the JavaScript package @noble/hashes 2.4.0: strings that end at or next to the end of a block, empty tuples and strings, block sizes from 1 to 337 bytes |
| `bits.vec` | The lines on strings of any number of bits from `tools/random/Sp800185.py 185 2`, with PyCryptodome 4.6.0 |
| `text.vec` | The examples in the standard, the conditions of 3.2, 3.4, 7.2 and 8.4, and the settings of Table 1 with PyCryptodome |

The ACVP files use two conventions of their own for strings that end within a byte, and the cases concerned run through an adapter.

- **KMAC, 1203 of 1600 cases.** A key that ends within a byte enters `bytepad` as whole bytes, with its last bits at the top of the last byte, where 4.3 puts the zeros after them. These cases run on cSHAKE, `bytepad` and the encodings, with the key in that form ([ACVP-Server issue 352](https://github.com/usnistgov/ACVP-Server/issues/352)). The 188 further cases in which these last bits are zero run on KMAC itself.
- **ParallelHash, 73 of 404 cases.** len(X)/8 in step 1 is rounded down, so that the last one to seven bits are in no block if whole blocks precede them. These cases run on the message without those bits ([issue 440](https://github.com/usnistgov/ACVP-Server/issues/440)).

Apart from these 188 keys, no outside source that follows the text has a key, a function name, a customization string or a string of a tuple that ends within a byte, a last block of ParallelHash shorter than a byte, or Appendix B. The vectors for these come from a transcription in Python, in which only Keccak is from outside.

Terms of the sources: the documents cited (their own terms); ACVP-Server (NIST); Wycheproof ([Apache-2.0](../LICENSE.wycheproof)); Botan (BSD-2-Clause); NIST's examples (NIST); tiny-keccak (CC0-1.0); OpenSSL (Apache-2.0).
