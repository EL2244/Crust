# Vectors for the second text of RFC 9861

| Files | Origin |
|---|---|
| `rfc-*.vec` | The 67 vectors of section 5, each for the body's definition and the pseudocode, by `tools/rfc9861-second.py` |
| `text.vec`, `edges.vec` | The examples in the text, and the ends of each domain |
| `steps.vec`, `kp.vec` | From the vectors for FIPS 202: NIST's example on 30 bits, and KECCAK-p[1600, 12] |
| `pycryptodome.vec` | `tools/random/Rfc9861Second.py 9861 8` with PyCryptodome 4.6.0, of whose KT128 lines the first two are kept |
| `noble.vec` | `noble.mjs` with @noble/hashes 2.4.0: ends of chunks, KT256, HopMAC and the defaults |
| `../Rfc9861/noble-hashes/`, `vdaf/` | The files of noble-hashes and the VDAF draft for the first text |

The RFC has no vectors for HopMAC.

Terms of the sources: the documents cited (their own terms); NIST's examples (NIST); noble-hashes (MIT).
