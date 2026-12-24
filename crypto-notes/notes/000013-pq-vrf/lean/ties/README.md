# Ties from Rust to Lean

A *tie* is a proof that the portable build of a Rust crate, as the tools Charon and Aeneas translate it to Lean, computes its model in Lean. The model is the scheme on which the security theorems are stated or, for the crate of shared primitives, the specifications of those primitives. The translations of the note's six crates are in the folder VrfRust, and the proofs about them are in VrfRefine. For each tie, [TIES.md](../TIES.md) says what it proves, and [LAWS.md](../LAWS.md) says what it takes as given.

The project imports the models of Rust's library and the Keccak lemmas from [note 000001's ties](../../../000001-threshold-ml-dsa/lean/ties/README.md), plus Aeneas's library, which [tools/aeneas](../../../../tools/aeneas/README.md) sets up once. `translate.py` generates VrfRust; the note's `check.sh full` runs the checks.

The folder `test/` tests the translations and the ties. Each script NAME-run.sh compiles a translation with note 000001's [`recompile`](../../../000001-threshold-ml-dsa/lean/ties/test/recompile/README.md) and plays the crate's vectors on it. Its head tells what it plays and, for most long runs, how long it takes. Some [mutants of the crates](../../mutants-survivors.txt) pass all tests and are refused by nothing but a tie. Under `check.sh mutants`, [test/mutants.py](test/mutants.py) translates each of these and fails unless the named module then fails.

Three folders tie none of the crates.

- VrfRefine/Raw goes from the models' typed oracles, whose points are not strings, to [one hash on strings](../TIES.md#one-hash-for-typed-oracles).
- VrfRefine/Vole collects lemmas for the ties of [`ascon-vrf`](../../designs/d-symmetric/rust/README.md), the crate of the [Ascon VRF](../../designs/d-symmetric/README.md#3-the-ascon-vrf).
- VrfRefine/Walk runs the model of the [secret walk](../../designs/d-hash/README.md#5-several-messages-in-a-slot) on SHA-256 and compares its results with the values from [ref.py](../../designs/d-hash/ref.py).
