# Vectors for RFC 9420

The RFC has no test vectors beyond three lengths and its figures.

| Files | Origin |
|---|---|
| `text.vec` | The examples in the RFC, and values on both sides of each requirement. The keys in the tree for Table 15 are random. |
| `mlswg/*.json` | The working group's files: the folder `test-vectors` of [mlswg/mls-implementations](https://github.com/mlswg/mls-implementations) at commit 66e31c5, with every case for the seven cipher suites, not sampled here |
| `mlspp/*.json` | Computed by mlspp, in the copy that D++ 10.1.6 includes, through `mlspp/generate.cpp`, in the same format |

The lines follow the steps that the working group lists for each file. The converter adds refusals: messages, ciphertexts and signed content with one bit changed, and encodings with a byte more or less.

In `mlspp/passive-client.json`, a group of mlspp clients goes through random operations, and the vector has what one member receives. For the other direction, `tools/random/Rfc9420.py` creates Commits and Welcome messages that have to equal those of the definitions byte for byte, and `generate verify` has mlspp process them.

Of the four longest files in `mlspp/`, a part of the program's output is kept that has every cipher suite. Of the trees in `mlspp/tree-validation.json`, those for the suites 1 to 6 are also validated.

Terms of the sources: the documents cited (their own terms).
