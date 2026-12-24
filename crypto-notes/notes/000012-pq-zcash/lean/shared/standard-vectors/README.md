# Published vectors for the signature definitions

Five folders state theorems about the verifier of ML-DSA or SLH-DSA as [note 000014](../../../../000014-standards/) defines them, four via short adapters to each folder's types. [Answers.lean](Answers.lean) runs these definitions as compiled code on NIST's ACVP vectors and Wycheproof's; on every case the definitions can handle, [the outputs match](../../../code/shared/standard-vectors/lean_complete.txt). No theorem depends on this test.

| Definitions | What is run |
|-|-|
| [Hidden standard signatures](../../signing/hidden-stock-signatures/) | `ML_DSA.Verify` and `Verify_μ` of note 000014 themselves, with its test of lengths, for ML-DSA-65 and ML-DSA-87 |
| [The SLH-DSA circuit](../../systems/recursive-design-exchanged-parts/slh-dsa/) | `SlhRows.verify`, and at M′ the form `Fast.inner` that the proofs follow, for SHA2-128f |
| [The flat ledger](../../systems/flat-ledger-theorems/) | `Slh.Verify`, for SHA2-128f and SHAKE-128f |
| [The logged design's validators](../../systems/lean-validator-trust/) | `RefusalTests.slh`, for SHA2-128f |
| [The transparent pool](../recursive-ledger/README.md) | Key generation, signing and verification for SHA2-128f |

[Edges.lean](Edges.lean) adds boundary cases of ML-DSA, namely the ends of the ranges in Decompose and UseHint.

[The programs' folder](../../../code/shared/standard-vectors/) has the vectors and the driver, `python3 run.py --lean`.
