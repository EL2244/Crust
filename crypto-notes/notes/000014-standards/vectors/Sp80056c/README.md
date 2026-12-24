# Vectors for SP 800-56C

| Files | Origin |
|---|---|
| `acvp/` | NIST's ACVP-Server, commit c719d09ba78c |
| `../Rfc5869/` | The vectors for HKDF from ACVP and Wycheproof, run on the two-step method |
| `../Fips202/`, `../Sp800185/` | ACVP's vectors for SHA-3 and KMAC, run on the bit order of 3.1 |
| `text.vec` | Tables 1 to 5 and the limits on lengths, written from the text |

The standard has no examples. The ACVP variant without a counter is not in the text, and its vectors test the auxiliary function alone. NIST's two-step vectors use HMAC in feedback mode only, so AES-CMAC and the other modes are compared with outside functions composed in the random vectors. For strings that end within a byte, the only outside source is the vectors for SHA-3 and KMAC themselves.

Terms of the sources: the documents cited (their own terms); ACVP-Server (NIST); Wycheproof ([Apache-2.0](../LICENSE.wycheproof)).
