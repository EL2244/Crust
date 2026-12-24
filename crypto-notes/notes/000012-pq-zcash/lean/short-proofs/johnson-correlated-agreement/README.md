# Mutual correlated agreement up to the Johnson bound

These files check [the short proof of mutual correlated agreement](../../../notes/short-proofs/johnson-correlated-agreement.md) for lines, that is, for folds f + zg of two words. A challenge z is *bad* if the fold matches a Reed–Solomon codeword on a set of at least A positions where f or g matches none. The code has degree at most D and any n distinct evaluation points.

## The bound

`CorrAgreeCount.bad_count` is part 1 of the page's theorem, over any field of positive characteristic. Given D < A ≤ n and integers (m, B, H) that satisfy the counting inequality, every finite set of bad challenges has size at most

    ⌊2BH + (n−D)/(A−D) · (B + H(1 + 4DB)) + (n−D)B⌋.

This number is `CorrAgreeCount.bound`, and equals ⌊E + H + B⌋ for the page's E. The counting inequality may use any c ≤ mA in place of mA. `CorrAgreeCount.Cert` is a closed form that the kernel can decide, and `CorrAgreeCount.Cert.count` derives the counting inequality from it.

`CorrAgreeCount.interleaved_count` is part 3. It gives the same bound for any number of rows over a field of q elements, if `Cert` holds and the bound is below q − 1. It rests on `LeafProofGame.mca_interleave`, which averages over combinations of the rows and loses a factor q/(q − 1). Below q − 1, that factor is too small to reach the next integer.

| On the page | In Lean | File |
|---|---|---|
| Lemma 1(a) | `bad_of_set`, `set_of_bad` | `LargestThresholdRows.lean`, `AgreementInstances.lean` |
| Lemma 2 | `interp` | `InterpolationStep.lean` |
| Lemma 3, over any domain | `elim` | `EliminationStep.lean` |
| Lemma 4, in existential form | `recur` | `TaylorRecurrence.lean` |
| Lemma 5, in existential form with e = 2K | `value_rep` | `GenericPointValues.lean` |
| Lemma 6, with weaker constants | `sep_case` | `CorrelatedAgreementBound.lean` |
| Lemma 7 and the sum over factors, as one induction | `transfer` | `CorrelatedAgreementBound.lean` |
| The counting step of Lemma 11 | `johnson` | `JohnsonCounting.lean` |
| Lemma 12, for challenges from the whole field | `lower_bound` | `AgreementInstances.lean` |

`first_level` is an instance over a field of 2^192 elements, at n = 196608, D = 8191 and A = 40156. At most a 2^-140 share of the challenges is bad for any words, and at least 156453 are bad for some. An example in the same file shows that the bound fails without the counting inequality.

Part 2, characteristic 0, curves of higher degree and the exact E are not formalized here.

## Parameters

For the table under "Choosing the threshold", in Section I of the page, `big1` to `big4` check the first row of each code and `nextOpening1` to `nextOpening4` the third. Each checks the certificate, the bound over q to a tenth of a bit, and that the query round meets its target at A and misses it at A + 1. `row1` to `row4` check the certificates of the second rows, with bounds to a whole bit. `fewer` checks that one opening fewer fails at the least A with A² > nD.

`shape0` to `shape25` deal with 26 parameter sets (*shapes*) of [the wallet proof's system](../../../notes/short-proofs/blake3-leaf-proof.md), checking the certificates and round errors of each at q = 2^192. The checks count the grinding that precedes each query round. `shape10` and `shape23` have a target of 2^-148, and the rest have 2^-128. Shapes 9 and 14 coincide on every parameter these checks inspect. [The wallet proof's folder](../blake3-leaf-proof) proves that, in the model below, any shape that passes this check has these errors for a well-formed relation of the prototype's sizes (`shape_sound_zk`, `shape_sound_plain`).

## The wallet proof

The remaining files model the wallet proof's verifier as a game, which [the wallet proof's folder](../blake3-leaf-proof) builds on. `LeafProofGame.mca_soundness_zk` and `LeafProofGame.mca_soundness_plain` say that an accepted transcript with no bad challenge has a valid witness, assuming mutual correlated agreement, a well-formed relation (`Rel.Good`) and, at each level, D < A ≤ n and A² > nD. Like all the theorems of this section, they take the first committed table and its points to lie in the subfield whose elements the relation reads as bits, which the format of a commitment ensures. In characteristic 2, `CorrAgreeCount.mutualAgreement_of_cert` replaces the hypothesis of mutual correlated agreement by a certificate, which gives `CorrAgreeCount.mca_soundness_zk_cert` and `CorrAgreeCount.mca_soundness_plain_cert`.

Each round of the game carries its own error, and *bad* refers to it, so these four theorems state no level. `AcceptanceProbability.lean` supplies one. `val` is the best acceptance probability of any prover, and from a doomed state `val_le` bounds it by the number of rounds times the largest error. At the parameters of `shape9`, `sound9` gives 62 / 2^128 when the list of the first commitment holds no valid witness. In `RelationInstance.lean`, `exists_rel` meets its hypotheses, and `false_statement` applies it to a relation with no witness. For the relation `blockRel`, which has a witness, and the same codes, with their grinding, `true_statement`, in [`HonestAcceptance.lean`](../blake3-leaf-proof/HonestAcceptance.lean), gives an accepted transcript with no bad challenge, and shows that the zero commitment has none.

The model has product and dot-product constraints (`Rel.err_plain`, `Rel.err_dot`) and messages of any length, and it has no extractor. It batches the claims with the powers of α in the prototype's order (`Rel.pw_two`). In the last query round it takes the powers γ^(j+2), where the prototype takes γ^(j+1). The shapes are those of profile P1.
