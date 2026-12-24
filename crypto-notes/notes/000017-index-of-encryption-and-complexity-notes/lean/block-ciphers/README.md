# Public-key encryption from block ciphers: common proofs

This project has no paper of its own. It holds the proofs that several papers on block ciphers have in common, and it builds on
the projects `pke-from-three-xors` and `bridges`. It uses Lean 4.34.1 and Mathlib.

Each of those papers has its own project, which states the paper's results, says what one must read to trust them, and checks
them together with everything that they use from here. The files in `Definitions` and `Statements` give the form in which the
theorems are proved here.

Each file below gives the outline of an argument and its main theorems. The folder of the same name has the details.

| File in `BlockCiphers` | Subject |
| --- | --- |
| `Scheme` | The two requirements of the encryption scheme: pseudorandom formulas and a hard hint problem. Start here. |
| `SumsOfProducts` | Shallow formulas are short sums of products. |
| `SchemeSecurity` | The scheme is secure if the two requirements hold. |
| `ShortWitnesses` | The hint problem is hard if short witnesses are hard to find. |
| `AnyShallowCipher` | Encryption from a shallow keyed function that is hard to learn. |
| `LargeSBoxes` | CBC-MAC over a secret table. |
| `SecretSBoxes` | Three layers of secret S-boxes, Feistel networks and truncated PMAC. |

`Background` has lemmas that several of these use, and `PseudorandomFunctions` has one file, on natural properties.
`Standard` has notions of encryption and learning in the terms of the shared
library, and relates them to those of `Definitions`. The statements of notes 000042, 000073 and 000075 import `Standard.Encryption` or `Standard.Learning`, so what has to be read for them includes these two files.

## Short names

The proofs keep the working words of `pke-from-three-xors`, which [its README](../../../000018-pke-from-three-xors/lean/README.md) translates, and add these.

| Name | Meaning |
| --- | --- |
| `lam`; `V m`; `Idx` | key length; strings of `m` bits; the positions of the bits of a type |
| `Kdm` | the namespace of the reduction in `ShortWitnesses`, named after key-dependent messages |
| `Sec` | a security requirement, mostly that pads are pseudorandom |
| a final `H`, as in `SecH`, `PartsH` | the form with headers, for keys that need no sampler |
| `UXC` | an XOR of small circuits whose description is computable in polynomial time |
| `gr_`, `gn_`, `gb_` | four-branch network: rounds and reconstruction, types, sample system |
| `sp_`, `ae_`, `pm_` | sample systems for the Feistel network, the AES-like cipher and PMAC |
| `sk_`, `ak_` | keys from the codebook for the Feistel network and the AES-like cipher |

Any other two-letter prefix, such as `pe_` in `TwoSums/Periods`, marks the auxiliary lemmas of one or two files.
