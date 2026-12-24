# Vectors for FIPS 205

| Files | Origin |
|---|---|
| `acvp/` | `internalProjection.json` for SLH-DSA-keyGen, -sigGen and -sigVer, revisions FIPS205 and FIPS205-tr1, from NIST's ACVP-Server, commit c719d09ba78c |
| `boringssl/` | The files in `crypto/slhdsa` of BoringSSL, commit 32e349419193: other runs of ACVP, and two pre-hash signatures by BoringSSL |
| `botan/` | The files of these names, ending in `.vec`, in `src/tests/data/pubkey` of Botan, commit a473354ff73b: keys and signatures, and WOTS+ and FORS values from the reference code of SPHINCS+ 3.1 |
| `circl.txt` | Keys and signatures on pseudorandom inputs, computed by `go/` with Cloudflare's CIRCL 1.6.5 |
| `text.vec` | The values in the standard |

A generated signature is compared by its SHA-256 digest. Revision FIPS205-tr1 also tests six parameter sets that the standard does not list, with `d = 1` and `lg_w` of 2 or 3. Their signatures are verified, which tests the definitions away from `lg_w = 4`, but their keys and signatures are not generated, since each takes more than 10^8 hashes. The files do not give the values of these sets, and those in `tools/convert/Fips205.py` are the ones under which the valid signatures verify. The OIDs of the eight pre-hash functions that the standard does not print are confirmed in the same way.

WOTS+ is the same in SPHINCS+ 3.1, and FORS differs in how it reads its indices (Appendix A), so the converter rearranges the bits of the message. The randomized signatures in `slh_dsa.txt` come without their randomness and are left out. No outside source here gives other intermediate values, so `tools/random/Fips205.py` computes the inner functions in another form, on small trees.

Terms of the sources: the documents cited (their own terms); ACVP-Server (NIST); Botan (BSD-2-Clause); BoringSSL (Apache-2.0).
