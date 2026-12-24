# Test vectors

Written by `python3 ../code/reference/make_vectors.py`. Inputs are 96 or 132 bytes and outputs are SEC 1 compressed points, with `00` for the identity; both are given in hexadecimal. SHAKE256("…") denotes that many bytes of output on the ASCII string, used as a test input without domain separation.

| File | Content |
|---|---|
| `derive.json` | the constants; `vectors` for DERIVE, with s, t, good, sq, other and the case (the element used, the abscissa returned); `try_vectors` for one try of the inverse (the point, c and z; s and t if accepted) |
| `fourth-root.json` | `output` of the fourth-root map, and `inverse_in_power`, the output of the variant with the inversion inside the power |
| `baselines.json` | the maps compared with these two, by their names in `code/c`, each with its own input length; here the output is x and y, zeros for the identity |

RFC 9380's vectors are read from [note 000014](../../000014-standards/vectors/Rfc9380): those of the RFC's appendix, and the lines for P-384 and P-521 that it computed with CIRCL and with the Rust crates p384 and p521.
