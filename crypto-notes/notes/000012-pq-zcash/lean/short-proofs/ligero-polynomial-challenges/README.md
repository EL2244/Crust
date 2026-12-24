# Ligero with polynomial challenges and rational openings

These files check the proximity theorem of [the argument](../../../notes/short-proofs/ligero-polynomial-challenges.md), the soundness of a close variant of its oracle proof, and the round errors of its parameter sets. The argument combines Reed–Solomon rows with random polynomials, extracts rows that are fractions, and reads those in an extension field.

## What is proved

**The proximity theorem.** `LigeroProximity.bad_challenge_le` and `LigeroProximity.bad_challenge_poly` are Theorem 1, for any word, with repeated evaluation points allowed (`ShiftedNormRelations.lean`). The bound is `LigeroProximity.pinError`. `LigeroProximity.bad_challenge_gen` gives a form for a challenge generator, in terms of the probability that it lands in a fixed subspace (`GeneralChallenges.lean`). Uniform coefficients meet its hypothesis with probability Q^−ρ at codimension ρ (`gen_uniform`). Short seeds get nothing from it: some subspace holds the challenge of any one seed (`gen_floor`), so at the running example the bound is at least 1 for every generator with at most 2^8487 seeds (`gen_floor_running`).

**The commitment.** `RationalOpening.core`, `RationalOpening.rbr` and `RationalOpening.sound_adaptive` cover Lemma 2, with the opening taken on the whole agreement set, together with the pole check and the last round (`AlgebraicCore.lean`). `ComposedSoundness.rbr_ext` states it for the extractor's array.

**The oracle proof.** This variant writes the descent with traces, runs the pole check in dedicated rounds, and draws its q positions as a set. Binary R1CS is a special case of its relation (`StateRestoration.r1cs_bits`). `ZerocheckDescent.stepsZerocheck_sound_affine` treats its zerocheck followed by any sound descent, and `ZerocheckDescent.Proto.step` assembles the descent from `descent_sound`, one field extension per step. `ComposedSoundness.rot_sound` and `AffineOracleProof.knowledge_sound` establish interactive knowledge soundness against an adaptive prover, and `AffineOracleProof.complete` establishes completeness (`WholeIop.lean`).

**State restoration.** For the same variant, `StateRestoration.rot_r1cs_sr` bounds the knowledge error by t·ε against a prover who makes t moves and may resume from any transcript that it has reached. Here ε bounds each round's error after a whole number of grinding bits.

**Parameters.** Theorems such as `LigeroProximity.r_128_32_20` (128 bits and 2^20 witness bits, for the set chosen at budget 2^32) check a parameter set's side conditions and every round error after grinding, with exact binomials evaluated in the kernel (`GrindingRows.lean`). They prove `LigeroProximity.RowGround`, which counts the last round's grinding in tenths of a bit. `StateRestoration.row_sr` carries every such set to the state-restoration bound, with that grinding rounded up to whole bits (`CertifiedRow.lean`). The page's running example, with its fields built, is `RunningExamples.rot_running`, and `iop_running` gives the public data of the interactive form there. `BrokenVariants.rotM_broken` shows that the verifier fails without the check on the sum of z′, or without the check on its values at the opened positions, even with the bound on its degree kept. All three are in [`deep-pin`](../deep-pin).

**Results for other pages.** `StateRestoration.rot_gkr_sr` gives the bound t·ε when a layered circuit takes the place of R1CS, with the rounds of `LayeredSumcheck.AndLayerRounds.circP`. It serves [the tower of Keccak layers](../../../notes/recursion/keccak-layer-tower.md). `StratifiedQueries.lean` bounds the last round when one position is drawn from each of several disjoint sets, for that tower and for [the seeded test](../../../notes/short-proofs/seeded-polynomial-pin.md).

## The model

The model is the oracle proof, with a salted state-restoration oracle. The Merkle tree, the chained transcript, quantum queries and byte counts lie outside it.

The extractor is any function that meets the specification `ComposedSoundness.IsExt`. `ComposedSoundness.ext_exists` shows that the specification can always be met. The extractor's running time is not modeled.

## Names

| In Lean | On the page |
| --- | --- |
| `κ` | k − 1 |
| `s0` | s, the bound on the denominator's degree |
| `z1`, `z2` | The response z, and the linear test's z′ |
| `G` | The space of a challenge's coefficients, with Q elements |
| `pin` | The proximity test |
| `rot` | The oracle proof with rational openings |
| `RowGround` | A valid parameter set |
