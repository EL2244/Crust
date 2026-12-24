# The Lean proofs

Choose any number of rounds, and then make the array wide enough. If the cipher with secret S-boxes is secure against known plaintexts, then public-key encryption exists, and if it is subexponentially secure, then so does obfuscation. These files prove this all the way from the assumption to the scheme and its running time. They use Lean 4.34.1 and Mathlib, and assume no result from the literature.

**To know what is proved,** read [the cipher](ManyRounds/Definitions/Cipher.lean), [the assumption and the conclusions](ManyRounds/Definitions/Security.lean) and [the statements](ManyRounds/Statements.lean). They take distributions, circuits and encryption from the library `shared`, and four definitions from the folder `Paper` of `pke-from-three-xors`: `AlmostPerfectObfuscationExists` and, for the hint problem, `Description`, `hintInstance` and `circuits.Computes`.

| In the paper | Statement | Proof |
|-|-|-|
| Theorem 1.1 | `EncryptionFromAnyNumberOfRounds` | `Main` |
| Theorem 8.2, with any Latin squares | `EncryptionFromAnyLatinSquares` | `Encryption` |
| The first is a case of the second | `ShiftsFormALatinSquare` | `Cipher/Shifts` |
| Width makes up for rounds (Sections 2 and 7) | `CipherIsAShortSumOfProducts` | `SumOfProducts` |
| Circular security (Proposition 8.3) | `HintProblemIsHard` | `HintProblem` |
| Random matrices have the two properties needed (Section 8) | `RandomMatricesAreSuitable` | `Cipher/RandomMatrices` |
| Four rounds can be broken (Section 4.1) | `FourRoundsAreBroken` | `Cipher/FourRounds` |
| Another round can only be safer (Section 5) | `AnotherRoundIsSafer` | `Cipher/AnotherRound` |

Three more statements check the definitions: designs exist, the cipher is a permutation, and the assumption holds for one pair. [Sanity.lean](ManyRounds/Sanity.lean) goes further. Every word can affect every other after two rounds of mixing. The assumption holds against every size for about √*N*/*D* pairs, and large circuits break it with *rN* + 1 pairs. They also solve the hint problem, and the class of all functions is not a short sum of products.

The facts that the paper quotes are imported with their proofs from `pke-from-three-xors`, `block-ciphers` and `pke-from-worst-case-mcsp`. Those proofs work with the circuits and distributions of the library `common`, and so does the folder `Hint`. `Cipher/KnownPairs` and `Hint/OneString` translate, and no statement depends on that library.

## The proof of circular security

Start at [HintProblem.lean](ManyRounds/HintProblem.lean). Each file below is in the folder `Hint` and explains one step. Most keep their details in a folder that bears the file's name. The files follow the plan of Section 3, but most steps have shorter proofs than in Section 9 and use different parameters. So the Lean verifies the proposition, and not the printed lemmas.

| In the paper | File | What is different |
|-|-|-|
| The answers determine the S-boxes (Lemma 9.1) | `References`, `Receiver` | Independent lists give the fingerprints. Horner's rule in the cross ratio then reaches the whole field. |
| The plaintexts exist (Lemmas 9.2 and 9.3) | `Plenty`, `Served` | The bounds hold for all partial assignments at once. |
| Most masks are fresh (Lemmas 9.4 and 9.5) | `Fresh` | Each position also shifts the line at random, so in Lemma 9.4 only the questions have to be counted. |
| Fresh masks are uniform (Lemma 9.6) | `Hiding` | A mask is one bit, and an AND of ORs replaces packed secret sharing. |
| The generator (Lemma 9.7) | `Generator` | It asks for *N*^(5*Dr*) pairs where the lemma has *N*², and its exponents are not named. |
| The garbled circuits (Lemma 9.9) | `Loop` | They are nested, and the lemma does not mention the cipher. The secret includes the shown ciphertexts, so the receiver recomputes the masks herself. |
| A solver breaks the cipher | `Distinguisher` | |

## What is not formalized

The number of products is bounded by 2^(*rn*/(log *D*)^γ) for every γ < 1/2. The paper gets the square root up to factors log log *D*, and its Lemma 7.3 covers all tensor networks. The Lean gives no explicit width.

It concludes that a scheme exists, and does not name the one scheme that serves for all numbers of rounds.

Because no width is named, the Lean statements of Theorems 1.1 and 8.2 in effect assume security at infinitely many widths, for a given number of rounds, and say nothing about any one width. The paper's proof of Theorem 8.2 fixes a threshold, and needs security at only one width above it.

The attack on four rounds is stated as a refutation of the assumption, for a key drawn in any way but for suitable matrices only. The paper allows any matrices. The attacks on more than four rounds appear in the paper as sketches, and are not formalized.

To check these proofs, run `python3 check.py pke-from-many-sbox-rounds` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
