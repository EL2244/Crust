# Vectors for the second text of SP 800-56C

| Files | Origin |
|---|---|
| `text.vec` | The tables, constants and examples of the text |
| `acvp.vec` | Evenly spaced short lines of NIST's KDA-OneStep, KDA-OneStepNoCounter, KDA-TwoStep and KDA-HKDF (ACVP-Server, commit c719d09ba78c) |
| `wycheproof.vec` | Evenly spaced short lines of Wycheproof's vectors for HKDF, at commit 3fa63dd0344a |

The complete files are read from the folders of the first texts. The vectors for HKDF run on the two-step method, and those without a counter on the auxiliary function alone. No outside source here gives an input that ends within a byte.

Terms of the sources: the documents cited (their own terms); ACVP-Server (NIST); Wycheproof ([Apache-2.0](../../../vectors/LICENSE.wycheproof)).
