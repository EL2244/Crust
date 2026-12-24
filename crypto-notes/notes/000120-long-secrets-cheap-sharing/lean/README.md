# Almost every access structure is cheap for long secrets: the Lean proofs

Every numbered result of the paper is proved here, with no assumptions. The lower bound of Section 3, that a multilinear scheme needs
an exponentially long secret, is proved too.

To trust the result, read [Definitions](LongSecrets/Definitions.lean), which follows Sections 2.2 and 5 of the paper, and
[Statements](LongSecrets/Statements.lean). Beyond Mathlib, they use only the shared library's uniform distribution (`unif`, `law`,
`pr`). [Sanity](LongSecrets/Sanity.lean) restates Theorem 1.1 in Mathlib's terms alone, as `headline_unfolded`: it counts families of
sets, the shares are linear functions of bit vectors, and privacy is a count of the dealer's coins. It also tests the definitions: for
example, there are 19 access structures on three parties, no scheme with an authorized set has ratio below 1, Shamir's scheme has
ratio 1, and the conclusions of `Headline` and `ProtocolsForLongerSecret`, with their multilinear schemes and protocols, fail for short
secrets.

The project uses Lean 4.34.1 and Mathlib.

| Paper | Statement | Proof |
|-|-|-|
| Theorem 1.1 | `Headline` | [Main](LongSecrets/Main.lean) |
| Section 2.3, the main step, for schemes of any form | `MarginStepForAnyScheme` | [AnyScheme](LongSecrets/AnyScheme.lean) |
| The step for multilinear schemes, as Lemma 6.2 uses it | `MarginStep` | [Multislices](LongSecrets/Multislices.lean) |
| Section 3, long shares and a long secret are needed | `SharesMustBeLong`, `SecretMustBeLong` | [Limits](LongSecrets/Limits.lean) |
| Section 3, constant width gives polynomial ratio | `NarrowMultislices` | Main |
| Section 3, Theorem 6.1 for protocols of any form, and for one bit | `MultisliceFromAnyProtocol`, `MultisliceFromOneBitProtocol` | [AnyProtocol](LongSecrets/AnyProtocol.lean) |
| Section 4.2, ratio 4 | `ProtocolsForLongerSecret` | Programs, from [Programs/Table](LongSecrets/Programs/Table.lean) |
| Section 5, longer secrets | `Repetition`, `RepetitionOfProtocols` | [Repetition](LongSecrets/Repetition.lean) |
| Theorem 6.1, Lemma 6.2 | `MultisliceFromProtocol`, `SchemeWithMargin` | Multislices |
| Theorem 7.1 (a), (b) | `ProtocolsForLongSecret`, `ProtocolsForShorterSecret` | [Programs](LongSecrets/Programs.lean) |
| Lemma 7.2, Corollary 7.4 | `exists_protocol_of_paths`, `ComputesFromEveryState.exists_protocol` | [Programs/Paths](LongSecrets/Programs/Paths.lean) |
| Proposition 7.5 | `exists_line_program` | [Programs/Lines](LongSecrets/Programs/Lines.lean) |
| Theorem 8.1 | `Korshunov` | [Korshunov](LongSecrets/Korshunov.lean) |
| Theorem 8.2 (a), (b), (c), with the ratios for even *n* | `LongSecret`, `ShorterSecret`, `LongerSecret` | Main |
| Proposition 9.1, with the bound exp(−(*h* − 3)²/28) of its proof | `chance_two_short`, `chance_le` | Korshunov, from [Korshunov/Spread](LongSecrets/Korshunov/Spread.lean) |
| Lemma 9.2, inequality (9.1) | `chance_mul_le`, `le_card_containing` | [Korshunov/Correlation](LongSecrets/Korshunov/Correlation.lean) |
| Lemma 9.3 | `finner` | [Korshunov/Finner](LongSecrets/Korshunov/Finner.lean) |
| Lemmas 9.4 and 9.5 | `countUpTo_le`, `card_containing_le` | [Korshunov/Counting](LongSecrets/Korshunov/Counting.lean) |
| Inequality (9.2) | `sum_le_card_mul_log` | Korshunov |

Lemma 7.2, Definition 7.3, Corollary 7.4, Proposition 7.5 and the steps of Section 9 are stated alongside their proofs, because no theorem's statement depends on them. Lemma 7.2 and the corollary give their protocols in the linear-algebra terms described below.

The paper's idea takes about twenty lines. It is `hasMargin_compose` in AnyScheme, and again, in the multilinear form that the main
theorem uses, `hasMargin_leaveOneOut` in Multislices.

## Where the proofs differ from the paper

- **Privacy is argued by linear algebra.** [Linear/Equivalence](LongSecrets/Linear/Equivalence.lean) shows once that, for multilinear
  schemes and protocols, reconstruction and privacy are conditions on a kernel. Each "the shares can be sampled given …" of the paper
  becomes a use of one lemma on composing schemes. Only AnyScheme and AnyProtocol argue by sampling, as the paper does.
- **Lemma 9.2** comes from Daykin's inequality, in Mathlib, instead of a coupling.
- **Lemmas 9.4 and 9.5** come from `hasRate`, which counts whole monotone families that agree on the sets of size more than *j*.
  Lemma 9.5 and inequality (9.2) allow any *h* with 1 ≤ *h* ≤ *n*/2, and `chance_le` allows any *h* with 5 ≤ *h* ≤ *n*/2.
- **In the program of Section 4.2,** the first server, not the last, adds the truth table.
- **Proposition 7.5** allows any number *b* of blocks, as long as *n* ≤ *bw*, and packs the bits by an unspecified injective linear map.
- **The step says what Shamir's scheme needs.** Section 2.3 splits the secret "with a threshold scheme". `MarginStepForAnyScheme` and
  `MultisliceFromAnyProtocol` ask that the number of secrets be a prime power greater than *n*, as Shamir's scheme does in Section 5.
  This holds for secrets of more than log *n* bits.

## What is not here

The formalization omits the results of other authors that the paper quotes for comparison but does not use. They are Khazaei's theorem that for some access structures every multilinear scheme has exponential ratio (the "exceptions" in the last sentence of the abstract, the reason for "almost" on the front page, and the 2<sup>Θ(*n*)</sup> in Table 1), the upper bounds in Table 1 other than ours, the subexponential schemes of Beimel and Farràs, the recursion of Beimel and Nir, the protocol of Applebaum and Arkis, the programs of Cook and Mertz with a constant number of turns, Korshunov's asymptotic count and its refinements, and the lower bounds of 3/2 and of Williamson. None of them is assumed.

The remark after Theorem 8.2 saves a factor *n*. It is proved here for even *n*. For odd *n* it rests on a finer form of Korshunov's
theorem, with three sizes in doubt, which the paper quotes and which is not formalized. The remark of Section 3 on quasi-polynomial shares depends on the protocol of Ball, Podolskii and Prior and on the CDS protocol for one bit that it gives. These are not formalized either; `MultisliceFromOneBitProtocol` is the step from that CDS protocol to the scheme. Two remarks of Section 3 are left out: the one
on entropy inequalities, and the one on low-degree dealers, which is the subject of
[Low-degree dealers need exponential shares](../../000119-low-degree-dealers-exponential-shares).

To check these proofs, run `python3 check.py long-secrets-cheap-sharing` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
