# *t*-wise independence in *O*(*t*) rounds, in Lean

The theorems on all three ciphers are proved here, with the constants that the paper prints, and so are the lower bounds. Nothing is assumed. The project uses Lean 4.34.1 and Mathlib.

## What to read

[Statements.lean](OptimalRounds/Statements.lean) has the theorems, and [Definitions.lean](OptimalRounds/Definitions.lean) has the three ciphers. Two short files of definitions are shared with the paper on AES: `Independence.lean` and `AESLike.lean`, in that paper's [AESIndependence/Definitions](../../000113-aes-like-t-wise-independence/lean/AESIndependence/Definitions). One example takes the S-box of AES from `AES.lean` in the same folder. Fields, matrices and permutation groups are Mathlib's. Finite probability, attackers with queries and circuit size come from the shared library. Everything else is proof, and the kernel checks it.

A cipher is a random function on blocks. Its probabilities are compared with those of a uniform permutation, and an attacker is any decision tree of queries to the cipher and its inverse.

| In the paper | What it says | In Lean |
|-|-|-|
| Theorem 1.1, or 9.1(b) | The number of rounds for the four-word cipher | `four_word_rounds` |
| | About 32*t* on a large block, and 38*t* on 128 bits | `four_word_large_block`, `four_word_128_bits` |
| Theorem 9.1(a), Section 2 | Four rounds add nearly a word of entropy | `four_word_norm`, `four_word_entropy` |
| Theorem 9.1(c), (d) | About 2*t* rounds are necessary | `four_word_wastes_half_the_key` |
| Section 1 | The range of *t* cannot be wider | `four_word_range_is_widest` |
| Theorem 10.3(a) to (d) | The structure of LowMC | `lowMC_secret_matrices`, `lowMC_public_matrices`, `lowMC_key_schedule`, `lowMC_lower_bounds` |
| Remark 10.4 | τ is below 0.85, and the norm of a round is at least about β<sup>*g*</sup> | `lowMC_size_of_tau` |
| The counts after it | About 6*t* rounds and the rest of the table, 7.31*t* on 129 bits, and *O*(*nt*/*g*) with *g* S-boxes | `lowMC_large_block`, `lowMC_129_bits`, `lowMC_partial_layers` |
| Theorem 11.2 | *O*(*t* + log *n*) rounds for the sparse cipher | `sparse_rounds` |
| Section 5 | Each of its rounds has *O*(*n*) gates | `sparse_gates` |
| Proposition 7.5, Remark 11.3 | The terms *t* and log *n* are necessary | `rounds_are_necessary`, `diffusion_is_necessary` |
| Remark 7.2 | Closeness gives security against adaptive queries | `closeness_gives_security` |

The hypotheses can be met. LowMC's S-box has no affine component (`lowMC_sbox_qualifies`), MDS matrices exist, and inversion and the S-box of AES satisfy (Generation) (`inversion_qualifies`, `sparse_ciphers_exist`). [Sanity.lean](OptimalRounds/Sanity.lean) tests the definitions. A uniform permutation is close with no error; linear rounds, or too few rounds, are not. A repeated linear round has norm 1 on two inputs. The identity fails every condition on S-boxes and matrices. The first matrix of a LowMC-like cipher can be left out, as it is in LowMC itself. All three theorems have instances.

## How it is proved

Each cipher has a top file that says how its folder fits together.

- [FourWords.lean](OptimalRounds/FourWords.lean). A product turns keys into multipliers (`key_after_gate`), and a slide and a turn mix at once (`Spans.cosLE`). Three uses of Kassabov's inequality (`one_more_group`) then lead from pairs of steps to all even permutations.
- [LowMC.lean](OptimalRounds/LowMC.lean). Four random states with sum zero keep that sum through the S-boxes with probability β<sup>*g*</sup> (`plane_survives_layer`), and no bias does much better: one round shrinks it by τ, even for two copies with the same matrices (`one_round`, Proposition 10.7). So collisions are rare, and Markov's inequality finishes the proof.
- [Sparse.lean](OptimalRounds/Sparse.lean). Three rounds leave only slow biases (`three_rounds`, Lemma 12.7), and trails control those (`medp_and_melp` and `two_large_sets`, Lemmas 12.4 and 12.5). That gives the norm (`small_norm`, Proposition 12.8). Section 13, where the delay occurs only once, is `small_separation`.

The general theory of angles between subgroups (most of Section 8), the generation of a column's alternating group and (Generation) for inversion are imported from the Lean of the paper on AES.

## Where Lean and paper differ

The theorems match the paper, but several lemmas differ from it, so the constants that the paper states for those lemmas are not what is checked.

- For the four-word cipher, the first slide and turn is split off before the three steps, and the errors come to √26/√*q*. Generation is proved inside the field.
- For LowMC, τ is defined with the least *c*₀ that the paper admits, and this choice implies the others. Step 1 of Proposition 10.7 uses one bit and all quadratic functions instead of four bits and a BCH code.
- For the sparse cipher, trails count active columns and not S-boxes, and (Local-sparsity) has the factor 6/5 for every *a*. `medp_and_melp` (part (b) of Lemma 12.4) and `small_norm` are stated for large *m* and *O*(log *m*) rounds and do not name their constants, while `two_large_sets` has 24*tq*<sup>2*d*</sup>√ζ. `three_rounds` covers *t* ≤ 2<sup>*m*</sup> on *m* columns, and `four_layers_decompose` is Lemma 12.7 in the form that holds for every *t*. There is one patch around each column, and about √(log *n*) stages.

`rounds_are_necessary` leaves the middle term of Proposition 7.5(a) to a lemma (`descFactorial_le_keys`), and adds the abstract's bound for statistical closeness. The table after Remark 10.4 assumes that *s* is *o*(*nt*), but Lean gives the cost for arbitrary *s*. The row for AES in Table 1 belongs to the other paper.

To check these proofs, run `python3 check.py t-wise-independence-linear-rounds` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
