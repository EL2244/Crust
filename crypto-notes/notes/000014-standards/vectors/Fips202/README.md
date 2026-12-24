# Vectors for FIPS 202

| Files | Origin |
|---|---|
| `acvp/` | NIST's ACVP vectors for SHA-3 and SHAKE on any number of bits, from ACVP-Server at commit c719d09ba78c. The cases of gigabytes are not run. These files put the bits of a last, partial byte at its top, except in the outputs of SHAKE 1.0, and the converter moves them to where B.1 has them ([ACVP issue 1627](https://github.com/usnistgov/ACVP/issues/1627)) |
| `cavp/` | NIST's CAVP vectors for byte-oriented SHA-3 and SHAKE, as redistributed by the Python package cryptography_vectors 50.0.2 |
| `cavp-bits/` | NIST's CAVP vectors for bit-oriented SHA-3 and SHAKE without the long messages, as redistributed by damaki/libkeccak at commit 4b7174fccbf5 |
| `xkcp/` | The designers' vectors, from XKCP at commit 79847d2922ff: each step mapping and round constant of KECCAK-f for widths 200 to 1600, traces of the sponge, and messages of 0 to 2047 bits for SHA-3, SHAKE and six sponges of widths 200, 400 and 800 |
| `botan/` | Botan's vectors for KECCAK[c], at commit a473354ff73b |
| `rooterberg/` | Rooterberg's vectors for RawSHAKE, at commit d446fbab802c, not sampled here |
| `examples/sha3-*.txt` | The text of two of NIST's examples with intermediate values, on messages of 30 and 1630 bits |
| `examples/bit-shake256.txt` | Two known answers of the Keccak team, on messages of 7 and 2047 bits, from Digest-SHA3 1.05 |
| `text.vec` | The examples in the standard, a few values worked out from it, and parameters that it does not admit |
| `widths.vec` | KECCAK-p and the family KECCAK for each width, computed by `widths/` with the round function of the Rust crate keccak 0.1.6 |
| `pycryptodome.vec` | `tools/random/Fips202.py 202 30 \| grep -vE '^(Alternate\|B \|rc )\|-bytes\| x 0 0 '` with PyCryptodome 4.6.0: messages that end within a byte, other capacities, 12 rounds |

No outside source here gives KECCAK-p with more than 12 + 2l rounds, where round indices are negative, or a sponge of width below 200. For these `widths/` supplies the round constants and the sponge itself.

Terms of the sources: the documents cited (their own terms); ACVP-Server (NIST); CAVP (NIST); cryptography_vectors (Apache-2.0 OR BSD-3-Clause); Botan (BSD-2-Clause); NIST's examples (NIST); XKCP (CC0-1.0); libkeccak (BSD-3-Clause); Digest-SHA3 (Artistic-1.0-Perl OR GPL-1.0-or-later).
