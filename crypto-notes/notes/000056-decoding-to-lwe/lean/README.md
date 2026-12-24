# Hard decoding implies high-noise LWE, in Lean

The paper's theorems are proved end to end, from their hardness assumptions alone. No published theorem is assumed. The attackers are Boolean circuits, or quantum circuits wherever the paper allows them. Theorem 1.1 and Corollary 6.5 import one fact from the project of the companion note, `one-hard-code-suffices`, as the paper does; nothing else depends on it.

## What to read
[Statements.lean](DecodingToLWE/Statements.lean) and the three files of [Definitions/](DecodingToLWE/Definitions), about 400 lines together. Theorem 1.1 needs only the first two statements, the first two problems and the classical case of `Attackers.DecisionHard`.

The project uses Lean 4.34.1 and Mathlib. The shared library defines the standard notions that Mathlib lacks: finite probability in Shared/Probability/Definitions; hardness, syndrome decoding, LPN, LWE and encryption in Shared/Cryptography/Definitions; the discrete Gaussian in Shared/Probability/Gaussian/Definitions; and circuits in Shared/Complexity/Definitions and Shared/Quantum/Definitions.

| Result | Statement | Proof |
|:-|:-|:-|
| Theorem 1.1 | `HardDecodingImpliesLWE` | `hard_decoding_implies_lwe` |
| Section 5: the same from log³ N errors, also for quantum attackers | `FewErrorsImplyLWE` | `few_errors_imply_lwe` |
| Theorem 6.4 and Proposition 13.2: subset sum, LWE and rounding. Also the hardness in Corollary 12.2, the shortest vector in the worst case, and the security of the scheme | `MainTheorem` | `main_theorem` |
| Corollary 6.5 | `ExpDecodingSuffices` | `exp_decoding_suffices` |
| The four implications of Section 6.5 | `FourImplications` | `four_implications` |
| Corollary 12.2 (a) and (b) | `LatticeGap` | `lattice_gap` |
| Theorem 12.4: correctness, and security from LWE | `SchemeIsCorrect`, `EncryptionFromLWE` | `scheme_is_correct`, `encryption_from_lwe` |

[Sanity.lean](DecodingToLWE/Sanity.lean) tests the definitions. Guessing does not refute the assumption, large attackers do decode, and the scheme has admissible parameters. With enough samples, LWE at a large ratio of modulus to width is statistically far from uniform, and so are rounding and sparse subset sum. Large attackers see such a difference, so the conclusions are about computation. Attackers of every kind can run Prange's algorithm and Gaussian elimination in polynomial size, so the assumption of Theorem 1.1 fails for a large exponent and its conclusion fails for narrow errors. They can also break a bad scheme. The steps listed in project.json also show that quantum hardness implies classical hardness, and that large attackers do approximate the shortest vector.

## The proof
[Main.lean](DecodingToLWE/Main.lean) joins the steps, and the file of each step explains its folder. For the idea of the front page, one large error as many small ones, read [SmallErrors/Lines.lean](DecodingToLWE/SmallErrors/Lines.lean), which needs nothing else from this project.

| Paper | Lean | File and folder |
|:-|:-|:-|
| Figure 1, Section 2.2 | `Lines.lines_pencil`, `.smallErrors_le_one`, `.two_explanations` | SmallErrors |
| Section 7 | the table in Tools.lean | Tools |
| Lemma 8.1, Proposition 8.2 | `Decoding.many_samples`; `lpn_of_decoding`, `lists_of_decoding`, `binary_problems` | BinaryProblems |
| Proposition 9.1, Lemmas 9.2 and 9.3 | `long_lists`, `HasShortKey.batchEncryption`, `pad_hard` | LongLists |
| The loop (9.2), Lemmas 9.5 and 9.6 | `Garbling.sum_advance`, `.loop_closes`, `.empty_case`, `.real_case` | LongLists |
| Proposition 10.1, Lemmas 10.2, 10.5 and 10.6 | `short_lists`, `MoreRows.low_rank_noise`, `.Selector.sum_selected`, `.Selector.pseudorandom`, `.more_rows` | ShortLists |
| Proposition 11.1 and its five steps | `small_errors`; `Lines.draw_lines`, `.hide_lines`, `.fix_weight`, `.more_samples`, `.any_dimension` | SmallErrors |
| Lemma 11.3 | `SubGaussian.tail`, `close_round_round`, `close_switch_reverse` | Gaussians, OtherModuli |
| Lemma 11.4, Theorem 6.4 (b) and (c) | `exists_noise`, `lwe_modulo_powers_of_two`, `lwe_with_any_modulus` | GaussianErrors, OtherModuli |
| Lemma 12.1, Theorem 6.4 (d) | `exists_offset`, `rounding_is_hard` | Rounding |
| Corollary 12.2 and the worst case | `short_vectors`, `shortest_vector` | ShortVectors |
| Theorem 12.4 | `SchemeParameters.correct`, `.secure_of_powersOfTwo`, `.secure_of_small_dimension` | Encryption |
| Lemma 13.3, and programs as circuits | `Attackers.Runs.mixture`, `Prog.mixture` | Attackers |

## Where the Lean differs from the paper
In the statements, quantum advice is a pure state. The paper allows a mixed one, which can be purified with twice as many ancillas. The blocks of a regular vector are the residue classes of its positions. Where the paper says "and therefore in the worst case", the Lean states GapSVP as it is usually defined, with a basis as its input. Correctness of the scheme holds even for messages that depend on the keys.

These remarks have no statement: the estimates of how large *n* must be (Section 5 and Remark 11.2), the sharp bounds from known attacks, and the sentences on closest vectors, unique shortest vectors and bounded-distance decoding. Like Theorem 12.4, the Lean says nothing about the scheme's running time.

The other differences are inside the proofs, so the Lean confirms the theorems but not every printed lemma.

- **Quantum attackers need no second pass.** The reductions of Sections 7 to 11.1 are programs that call the attacker as a black box, and Attackers/ compiles them to Boolean or quantum circuits.
- **The tools of Section 7 are narrower.** The lists of a subset sum all have one length, and Lemmas 7.3 and 7.4 take a polynomial modulus.
- **Lemma 8.1 is weaker.** It neither conditions the errors nor keeps the original instance in view, since the Lean's batch encryption needs neither. Proposition 8.2 (b) has a slightly smaller range of *t*.
- **Lemmas 9.2 to 9.6 are variants.** The batch encryption has two layers and hides the wrong seeds under LPN, not perfectly. Under Exp-Decoding its key marks a part of each list of a binary subset sum, not the intervals of Section 4.3. All passes of the garbled program are alike. A wider branching program takes the place of Barrington's theorem, and Chistov's method that of Mulmuley's.
- **Lemmas 10.2 and 10.6 have other parameters.** In Lemma 10.2 the sizes are powers of one number, and Lemma 10.6 takes the disguises and the pad as hypotheses.
- **A new sample is the sum of a fixed number of equations,** in Lemma 8.1 and Proposition 11.1.
- **There are no continuous Gaussians.** One lemma on rounding twice replaces Lemma 11.3 (b) to (d). The rest of Lemma 11.3, and Lemma 11.4, are stated for residues.
- **Lemmas 11.4 and 12.1 have one proof,** which uses a matrix with a dominant diagonal. Lemma 12.1 is stated for bounded errors that are zero with probability at least 7/8.
- **Lemma 13.3 costs more.** The size of the composed attacker is quadratic, not linear.

To check these proofs, run `python3 check.py decoding-to-lwe` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
