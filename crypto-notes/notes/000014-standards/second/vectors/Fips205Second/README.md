# Vectors for the second text of FIPS 205

| Files | Origin |
|---|---|
| `acvp/` | Tests chosen from the folders of the same names in NIST's ACVP-Server, `gen-val/json-files`, commit c719d09ba78c |
| `../Fips205/boringssl/`, `../Fips205/botan/` | As for the first text, where the operations are the same |
| `text.vec` | Table 2 and the values in the text |

The sets whose names end in `-24` are not in FIPS 205. Their signatures are verified because they have `lg_w` 2 and 3, and one layer.

Terms of the sources: the documents cited (their own terms); ACVP-Server (NIST).
