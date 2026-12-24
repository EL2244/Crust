# Public-key encryption from shallow block ciphers, in Lean

If one family of shallow ciphers is hard to predict at an exponent above 1/2, then public-key encryption exists. These files prove that from the cipher to the finished scheme, with its running time on a Turing machine. They also prove that the theorem fails relative to an oracle. They use Lean 4.34.1 and Mathlib, and assume no result from the literature.

## What to read

[`Definitions`](ShallowCiphers/Definitions.lean) and [`Statements`](ShallowCiphers/Statements.lean) come to about six pages, in the paper's words. The matching folders add networks, oracles and the more general forms of Part II. The library `shared` supplies circuits, probability, polynomial time, encryption and protocols. The five statements about the universal hint problem also use the format for circuits from *Three XORs*. That format is `Description` in `ThreeXors/Paper/StatementsInFull.lean`.

For the proof, start with [`Main`](ShallowCiphers/Main.lean), which puts the paper's three parts together. [`Examples`](ShallowCiphers/Examples.lean) tests the definitions: every network of O(log n) rounds has the required shape, a pseudorandom permutation in the usual sense meets our hypothesis, hard ciphers exist if depth is not restricted, weak ones are predicted, brute force solves the hint problem, each form of circular security can be met if size is not restricted and fails for weak schemes, and the test x = y has full rank for two groups and rank 1 for three.

| In the paper | Statement | Proof in |
|-|-|-|
| Theorem 1.2 | `AnyShallowCipher`, `AnyKeyLength` | `Main` |
| The front page, and Minicrypt | `OneSecureCipherSuffices`, `EveryCipherIsBrokenInMinicrypt` | `Main` |
| Networks qualify | `NetworksAreShallow` | `Networks` |
| Theorem 2.2, Proposition 12.5, Figure 1 | `ShallowFunctionsHaveLowRank`, `RandomTablesHaveHighRank`, `CipherTablesHaveHiddenLowRank`, `HiddenLowRank` | `LowRank` |
| Section 3 | `EncryptionFromLowRank` | `PublicKeys` |
| Section 4, the square | `CircularSecurityFromHardness` | `CircularSecurity` |
| From the cipher to Theorem 4.2(c) | `CipherMeetsBothHypotheses` | `Main` |
| Theorem 4.2 | `SchemeFromHintProblem`, `SchemeFromKeyDependentMessages`, `SchemeFromShortWitnesses` | `Main` |
| Natural proofs and 3-SAT | `EncryptionFromComplexityTheory` | `Main` |
| Proposition 4.3, Theorem 8.7 | `AnyPseudorandomFunction`, `AnyFunctionThatIsHardToLearn` | `Main` |
| Lemma 8.2 | `PseudorandomCiphersAreHardToPredict` | `Prediction` |
| Proposition 8.4, Lemma 8.6 | `FormulasIffNoNaturalProperties`, `FormulasHaveShortKeys`, `SecureCiphersGiveFormulas`, `SecureFunctionsGiveFormulas` | `Formulas` |
| Theorems 9.4 and 9.22 | `EncryptionFromCircularSecurity`, `EncryptionFromWorstCaseHardness`, `EncryptionFromFunctionsInNC1` | `OtherHypotheses` |
| Theorem 9.16 | `SchemeFromUniversalHints` | `Main` |
| Theorem 9.18 | `SolversComputeSums` | `Imported/Sums` |
| Corollary 9.20, Lemma 9.21(a) | `UniversalHintsFromSums`, `FormulasGiveGenerators`, `SumsFromWitnesses` | `CircularSecurity/` |
| Theorem 12.1 | `FailsRelativeToAnOracle` | `Oracle` |

The long arguments that several papers share are imported with their proofs, and the folder [`Imported`](ShallowCiphers/Imported) restates each in this paper's words. The scheme is in `pke-from-three-xors` and `block-ciphers`, the theorem on low rank and the two learners are in `block-ciphers`, the reduction of Section 11 is in `pke-from-worst-case-mcsp`, the eavesdropper of Barak and Mahmoody is in `walking-out-of-minicrypt`, and the isolation lemma and the rules for branching programs are in `common`.

## How it differs from the paper

**Statements.** Sizes are rounded down in hypotheses and up in PKE(β). A few hypotheses are weaker than printed: the exponent may be 1 (above 1 all keys can be tried), KDM security is required only against queries that are chosen in advance and with no bound on the size of encryption, and the universal hint problem has to be hard only at powers of two. Probabilities may be real where the paper has uniform coins, and a secret key need not be the coins that generated it. The inputs of an oracle gate can be negated at no cost. Relative to the oracle we rule out more than PKE(β): the scheme has to resist only eavesdroppers, and it may even consist of circuits.

**Proofs.** Part 2 starts from low rank for polylogarithmically many groups, which is more than Theorem 2.2 gives and is proved as `FewGroupsSuffice`. It carries out the construction for these tables instead of quoting Fact 7.5, and takes the weak PRF of Lemma 9.12(b) from them as well. Theorem 9.18 is deduced from the more general reduction of our paper on circuit minimization (note 000075), whose proof is arranged differently from Section 11. Part 3 goes one step further than the paper and ends with the plain hint problem of Definition 3.1. The learner of Lemma 8.9 is amplified by boosting instead of the XOR lemma. Lemmas 9.13, 9.15, 9.17 and 12.6 and Propositions 9.14 and 12.4 are proved only in the forms that the theorems need, with other constants.

The estimate of the key size and the remarks on attacks in Section 6 are not formalized.

To check these proofs, run `python3 check.py pke-from-shallow-ciphers` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
