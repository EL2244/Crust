# Vectors for RFC 9383

| Files | Origin |
|---|---|
| `text.vec` | Section 3.2, Appendix C and both sides of the conditions in 3.2 to 3.4 |
| `botan/` | `spake2p_custom.vec` and `ec_groups.txt` of [Botan](https://github.com/randombit/botan) at commit a473354ff73b: runs with other points M and N, on P-256, P-384, P-521, three Brainpool curves and numsp512d1 |
| `matter.json` | Values from the tests and pages of [connectedhomeip](https://github.com/project-chip/connectedhomeip) at commit 3e201930b301 and [matter.js](https://github.com/project-chip/matter.js) at commit aec864d19595: the vectors of draft 01 up to the hash of the transcript, points on and off P-256, and registration records. Matter gives the PBKDF the passcode alone, so these records begin at its output. |

No outside source here has vectors for the Edwards curves, for the input of the PBKDF or for a wrong confirmation. There, the random vectors take the groups, KDF and MAC from outside implementations, but not the steps of the protocol.

Terms of the sources: the documents cited (their own terms); Botan (BSD-2-Clause); connectedhomeip (Apache-2.0); matter.js (Apache-2.0).
