# One very hard code makes random codes hard, in Lean

The results below are proved end to end, for Boolean circuits, in Lean 4.34.1 with Mathlib. Nothing is assumed beyond their stated
hypotheses. Two results on MinRank are imported, with their proofs, from the project `pke-from-plain-minrank`: its Theorem 24.1 (our
Theorem 8.9) and its Proposition 9.4.

| Paper | Statement | Theorem in `Main` |
|-|-|-|
| Theorem 1.1: one very hard code makes decoding random codes hard, and LPN | `OneHardCodeSuffices` | `one_hard_code_suffices` |
| Theorem 1.1 with Lemma 19.1: the code is needed only at lengths of bounded ratio | `SomeLengthsSuffice` | `some_lengths_suffice` |
| Corollary 7.4: from many errors to fewer | `FewerErrors` | `fewer_errors` |
| Theorem 1.2: a worst-case code is enough | `WorstCaseCodeSuffices` | `worst_case_code_suffices` |
| The conclusion reaches Alekhnovich's public-key encryption | `EncryptionFromOneHardCode` | `encryption_from_one_hard_code` |
| Theorem 7.3 with Lemma 19.1: the errors may be sampled from public information | `SampledErrorsSuffice` | `sampled_errors_suffice` |

**To trust this,** read [`Definitions`](OneHardCode/Definitions.lean) and [`Statements`](OneHardCode/Statements.lean), about 120
lines. Beyond Mathlib, they use the shared library's definitions of distributions, circuits, indistinguishability, syndrome decoding,
LPN, the distance of a code, polynomial time, and encryption.

[`Sanity`](OneHardCode/Sanity.lean) tests the definitions. The hypotheses of Theorems 1.1, 1.2 and 7.3 and both parts of the
conclusion are computational: large enough circuits break each of them.
Prange's test leaves a code as in Theorem 1.1 at most *O*(*N*<sup>*a*</sup>) bits of security (`prange_limits_the_hardness`), and his
decoder, a circuit of size *n*<sup>6</sup>, finds *t* errors in a random code of length *n* and constant rate with probability 2<sup>−*O*(*t*)</sup> (`prange_decodes_random_codes`). The conclusion fails
for log *n* errors and for the noise rate 1/*k*. The usual conjecture about random codes, the hypothesis of Corollary 7.4, implies
the hypotheses of Theorem 1.2 (`worstCase_of_random`) and of Theorem 1.1 (`veryHardCode_of_random`, in
[`GivenCode`](OneHardCode/GivenCode.lean)).

## The proof

[`Main`](OneHardCode/Main.lean) is a one-page file that assembles the four steps of the paper. The three ideas of Part I are worked out in [`Ring/Closing`](OneHardCode/Ring/Closing.lean), [`Key/Prange`](OneHardCode/Key/Prange.lean) and [`Garbling/Gates`](OneHardCode/Garbling/Gates.lean). They meet in [`Ring/Main`](OneHardCode/Ring/Main.lean).

| Paper | Lean | Where |
|-|-|-|
| Section 7, Lemmas 11.2, 16.5: hybrids, masking, conditioning | `Near`, `Pseudorandom.chain`, `Hides`, `Near.given` | `Rules` |
| What one step hands to the next | `CodeFamily`, `MinRankIsHard`, `PlantedLists`, `BlocksAreHard` | `Objects`, `Blocks/Decoding` |
| Lemma 10.1, as printed; Corollary 10.2(a): the selector | `anticommute`, `selects` | `Pads` |
| Lemmas 10.3, 11.4, 16.7, 17.3: lowering a degree | `truncates`, `MaskFamily.merges` | `Degree` |
| Proposition 11.1: pads on single matrices | `matrixPads` | `Pads` |
| Lemma 12.1, Proposition 13.1: generator, hinting circuit | `Stretches.tree`, `exists_hintingCircuits` | `Hinting`, from `Assembly` |
| **Step 1,** Theorem 9.2 | `minRankIsHard` | `MinRank` |
| Lemmas 16.9, 16.10: a long code with few errors | `longCodes`, `sparsePads` | `Stretch` |
| Lemmas 16.11, 16.12: Prange's guess as a key | `prange`, `shortKeys` | `Key` |
| Lemma 15.13, Proposition 15.4: the ring | `PadsOnOneList.ring`, `plantedLists` | `Ring` |
| Lemmas 15.10, 15.15: garbling | `Sharing.independentPad`, `Sharing.fewerShares` | `Garbling` |
| Lemma 14.4; **Step 2,** Theorem 15.1 | `remove_low_rank`, `CodeFamily.someBlocksAreHard` | `Blocks`, `Main` |
| **Step 3,** Proposition 17.1, Corollary 17.2 | `one_round`, `more_checks` | `MoreChecks` |
| Lemma 18.2; **Step 4,** Proposition 18.3 | `NoisySamples.product`, `lpn_of_blocks` | `ToBits` |
| Corollary 7.8: from LPN to decoding | `decoding_of_all_rates` | `RandomCodes` |
| Section 20: worst-case codes | `veryHardCode_of_worstCase` | `WorstCase` |

Within the proof, the size of a circuit is its number of AND gates, so that affine reductions are free. The statements use only the usual size, and `Rules/Circuits` converts to and from it.

## Where Lean and the paper differ

- The given code may have any number of rows from *cN* up. Rows can be deleted, so this is equivalent to the printed form with
  ⌈*cN*⌉ rows (`veryHardCodeExists_iff`), which Theorem 1.2 concludes.
- Attackers toss no coins. Against a random instance the coins can be fixed to their best value, so nothing changes. For the
  worst-case code, which has to resist only deterministic decoders, this is a weaker hypothesis.
- **The second table pairs ideas, not statements.** Lemma 10.1 is stated as printed. Lean proves the other results in it in the forms the theorems need, with its own constants and often a shorter argument. So it checks neither the paper's proofs of these results nor their explicit exponents. The opening comments of the files say where their arguments differ from the paper's.
- The largest changes are these. Step 2 needs no public-key scheme, hinting circuit or GGM tree, and reduces the number of shares only
  twice. Prange's key selects positions by random linear equations, not by intervals. A round of Step 3 has one stage of the
  embedding. Section 20 uses an XOR lemma and a reverse hypercontractive inequality in place of relative entropy and Freedman's
  inequality.
- Some intermediate results are less general. Steps 2 and 3 start from the hardness of support learning given by Step 1, and not from MinRank alone. Step 3 starts from the code of Theorem 7.3, not from the weaker hypothesis NearExpSyn. Block decoding counts
  as hard if some distribution of sparse errors is hard, so Lemma 14.3 is not needed. Steps 3 and 4 and Corollary 7.8 assume hardness
  at all exponents, where the paper assumes one. Theorem 20.2 has no counterpart: Lean builds the decoder for codes of linear distance
  directly.
- Not used, and so not formalized here: Sections 8.5 and 8.6, the size from which the proof applies (Remark 9.3), and the shortcut for
  uniform matrices (Proposition 12.3).

To check these proofs, run `python3 check.py one-hard-code-suffices` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
