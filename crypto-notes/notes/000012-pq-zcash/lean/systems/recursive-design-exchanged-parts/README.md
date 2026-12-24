# Lean for the recursive design with exchanged parts

These two developments support [the page on exchanging the design's parts](../../../notes/systems/recursive-design-exchanged-parts.md). In their names and comments, a *row* is a constraint or a row of a table, a *dial* is a parameter, a *registry* is a set of circuits, and an *end* is a final theorem about the ledger.

## `fri/`: the ledger over a prime field

This treats the ledger's relations as a recursion over a prime field would prove them, with a hash value as a tuple of field elements. It works for any compression function.

- `registry_end` and `dials_end` are the main theorems. Suppose that the parameters pass the model's checks (`DialOk`), that the encodings meet the model's conditions, injectivity among them (`Fit`, `PeInj`), that the payments under each accepted proof share one anchor, that the root computed from them and that anchor has a finite, valid derivation, with signatures verified, and that no identifier of a transparent input or a mint recurs. Then the ledger is safe, or the calls made contain a collision or a preimage of zero, or a step of a derivation holds a preimage of the simulation trapdoor's constant. The trapdoor's constant is public, and nobody generates a secret for it.
- `end_mixed` and `end_poseidon` are their instances for the two layouts of calls: a compression on field elements beside BLAKE3, and that compression in all circuits. The compression stays a parameter.
- `red` shows that the tagged hash has no collision and no zero output if its primitive calls have none, for an injective encoding and tags below 2,047.
- `walk_rows`, `hist_rows`, `histp_rows`, `lh_rows` and `tab_rows` show that satisfied table rows give hash walks, short history reads and BLAKE3 calls. They take the row for the permutation as given.
- `pay_one`, `approve` and `mc_one` extend a valid derivation by the steps of a payment with one signer, of an approval and of a merge. No theorem meets all the hypotheses of `registry_end` on a chain.

That an extractor supplies the derivations is an assumption. The theorems begin there, above the bytes of a block; no program in this note implements these relations.

`Demo.lean` evaluates a toy payment on a toy hash. It is compiled code that uses unsafe casts to store intermediate values, so it is a test rather than a proof, and no theorem depends on it.

## `slh-dsa/`: SLH-DSA inside our own recursion

This treats SLH-DSA-SHA2-128f as the signer. It builds on [the shared recursion](../../shared/unseeded-recursion/README.md) at the Johnson radius, which the `Radius.lean` of [the folder `johnson`](../../short-proofs/self-verifying-proof-coding/README.md) selects. The 81 kB variant has its folded levels there and ends in the polynomial-multiplier test, so it is covered, and the 128 kB variant is not.

- `SlhRows.rows_verify` (in `SlhCircuit/SlhVerifyEnd.lean`) and `SlhRows.leaf_explicit` (in `SlhCircuit/ExplicitLeaf.lean`) assume that a mechanical check accepts the signature's circuit. Then every assignment that satisfies the circuit holds a key, a message of 32 bytes and a signature that `SlhRows.verify` accepts. That function is `slh_verify` of FIPS 205 as [note 000014](../../../../000014-standards/) defines it, read on strings of bits, and `SlhCircuit/StandardForm.lean` proves it equal to the form that the proofs follow. `SlhCircuit/OpensslVectors.lean` tests it, as compiled code, on three signatures that OpenSSL made and on six altered inputs.
- `RecursiveVerifier.Sx.know` and `stepQ` treat one proof whose circuit has a region of bit constraints, as the signature's does. The first gives round-by-round knowledge soundness with error $2^{-132}$, and the second a bound for classical queries to an ideal cipher. The extractor is not timed. `fld_safe2` gives the soundness of the fold over two tables.
- `key_binds` shows that, among sets of files that pass the check of their layout (`regOk`), the circuit digest fixes the circuits, up to a collision of BLAKE2b or BLAKE3.
- `slh_chain` begins with raw blocks and Lean's verifier, while `rec_slh` begins with raw blocks and, for each proof, a list of tables. Each concludes that either the ledger is safe or listed calls or headers exhibit a collision, a zero output or a preimage of the trapdoor's constant. No bound on any probability is given for the chain.
- `forge_dev` starts from the clause on signatures in that conclusion. That clause covers a given list of honest notes, and the releases of devices that follow their rules. The theorem concerns a spend of such a note, in a block under the SLH-DSA circuits, from an account that cannot reach its threshold without keys from a given list of seeds. Such a spend yields a signature that is accepted under one of those keys. Either a device with that key released its message for this very spend, or no device with that key released it.

The last three theorems assume extraction, sound folds and a mechanical check of the circuit files. Like `rec_chainP` (Theorem 5(c) of [the specification](../../../notes/systems/recursive-design-specification.md)), they use the design's own transparent pool, with the SHA-256 and SLH-DSA of note 000014. Even supply integrity assumes extraction for the signature's step. No chain is exhibited that meets the hypotheses on extraction.

The mechanical checks are Lean functions that return true or false. They look for the constraints that the proofs use, and do not read any others. The circuit files are variables in the theorems, and the whole check (`stAll`) passes on [the files of the 81 kB variant](../../../code/systems/recursive-design-exchanged-parts/slh-recursion/), with a table of one branch at test parameters. Because it runs as compiled code (`run/SlhCheck.lean`), a conclusion about those files trusts Lean's compiler. It also fixes a hash constant of the test network, so `slh_chain` applies only to that network.

There is no model of key generation and no bound on forgery. The theorems count positions and not keys: if an account that needs two signatures shows one key twice, one signature fills both positions (`twice`).
