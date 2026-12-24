# Vectors for the addendum to SP 800-38A

| Files | Origin |
|---|---|
| `acvp/`, `block.vec` | NIST's ACVP vectors, from ACVP-Server at commit c719d09ba78c |
| `rfc3962.vec` | The examples of ciphertext stealing in RFC 3962, the addendum's reference for CBC-CS3 |

The addendum has no examples. NIST's vectors have messages of 128 to 65536 bits. Of the 6236 cases with one block, all but two have a zero IV, under which CBC and ECB give the same result. `block.vec` has these two.

Terms of the sources: the documents cited (their own terms); ACVP-Server (NIST).
