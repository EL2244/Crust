# Variable-density LPN implies public-key encryption, in Lean

Every theorem of the paper is proved here, for the paper's own function and scheme and with its constants. No result from the literature is assumed. The hardness of the function appears only where the paper has it, as a hypothesis. The title is

```lean
def GivesPublicKeys : Prop := VariableDensityLPN → EncryptionExists Polynomially ∧ KeyAgreementExists Polynomially
```

To trust the results, read [Definitions](VariableDensity/Definitions.lean) and [Statements](VariableDensity/Statements.lean), about 270 lines together. Beyond Mathlib, they use the shared library's definitions of finite probability (`Law`), Boolean circuits (`HasCirc`), noisy equations, encryption, key agreement, polynomial time and the word RAM. Attackers are circuits, and the gates that a reduction adds to them are counted.

| Paper | Theorem | What it says |
|-|-|-|
| Title | `gives_public_keys` | The assumption gives public-key encryption and key agreement, with Turing machines as the parties. |
| Theorem 1.1; Theorem 3.5 for the scheme | `main_theorem` | The scheme is fast, correct, and secure against chosen plaintexts at size 2<sup>Ω(log² *N*/(log log *N*)³)</sup>. |
| Theorem 3.5 for LPN | `hardness_of_lpn` | LPN is that hard for every weight from *N*<sup>γ</sup> to *N*/2 and every real noise rate from *N*<sup>γ − 1/2</sup> to 1/2. |
| Proposition 3.6 | `reduction_to_lpn` | The reduction, which loses a factor *N*³. |
| Lemma 3.4 | `scheme_is_fast`, `scheme_is_correct`, `security_from_lpn` | Expected time *N*<sup>3 + *o*(1)</sup>, error 2<sup>−*N*/4</sup>, and a further loss of *N*². |
| Sections 1 and 3.3 | `less_hardness_suffices`, `subexponential_hardness_suffices` | The exponent ω(√(*n* log³ *n*)), and so *n*<sup>0.51</sup>, gives security against every polynomial size. |
| End of Section 3.3 | `exact_security`, `only_at_immense_sizes` | The exact bound. If *F* has at most *w* bits of security, this bound exceeds the running time only when log *N* > 2<sup>30</sup>. |
| Section 3.1 | `same_as_their_candidate`, `conjecture_suffices` | *F* is the candidate of Boyle et al., and each form of their conjecture gives the assumption. |

The folder [Sanity](VariableDensity/Sanity) tests the definitions.

- The notions of hardness can hold. Few samples of *F* are statistically uniform (`few_samples_are_uniform`), so Definition 3.1 holds for *L* up to about log *w* (`pseudorandom_at_small_exponents`), and LPN is hard at the noise rate 1/2 (`lpn_is_hard_at_half`).
- The ranges of Proposition 3.6 are not empty (`eventually_admissible`, `eventually_in_range`). From log *N* = 2<sup>31</sup> on, they contain parameters with *L* = *w* = *D* at which the exact bound exceeds *N*³ (`admissible_at_immense_sizes`).
- The notions of hardness can fail. Textbook attackers break the function if all its strings have one bit (`linear_case_is_broken`), if *L* ≥ 4*w* + 2 (`narrow_case_is_broken`), or if 2<sup>*L*</sup> exceeds a fixed power of *w* 2<sup>*D*</sup> (`shallow_case_is_broken`). They break LPN if it has no noise (`noiseless_lpn_is_easy`), and at the scheme's noise rate if *L* = *N*<sup>4/5</sup> (`lpn_of_scheme_is_subexponential`). A circuit with room for a table breaks the scheme (`scheme_is_broken_by_table`).
- A strict time bound also bounds the expected time (`draws_of_outputsLaw`), and a machine with a small expected time can be stopped early with a small error (`Draws.close_outputLaw`). What a machine prints determines the keys or the ciphertext (`write_injective`), and no machine prints the keys, bit by bit, in expected time below *N*³ (`cube_le_time`).

## The proof

Start from [Main](VariableDensity/Main.lean), and then read `lpn_from_function` in [Reduction](VariableDensity/Reduction.lean), which puts Section 4 together in twenty lines.

| Section | File in `Reduction/` | Main step |
|-|-|-|
| 4.1, masks | `Masks` | `long_strings_are_noise` |
| 4.2, locks | `Locks` | `lock_wrong`, `lock_unif`, `lock_opens` |
| 4.3 to 4.5, the program with two stacks | `Stacks` | `Stacks.exists_secret` |
| 4.6 and 4.7, the rows | `Tables`, `Tables/WrongGuesses`, `Tables/RightGuesses` | `rows_indist_keeping` for the wrong guesses, `row_keeping_right` for the right ones |
| 4.8, the end | `Padding`, `Parameters`, `Count` | `SomeSecretIsHard.lpn`, `parameters_of_width` |

A circuit has a fixed number of samples, so a copy in a lock looks at only 2<sup>*l*₀ + 2</sup> of them and is zero if none is suitable, as in Section 4.2 (`waitFor`). This limit is part of the reduction and occurs in none of the paper's theorems. The two secrecy steps are equalities of distributions that include the copies that found nothing. For opening, such a copy counts as wrong (`waitFor_pr_le`). It occurs with probability at most 1/8 (`rarely_none_suitable`), which is part of the error 1/4 of one copy (`copy_right`) behind the bound of `lock_opens`.

The folder [Scheme](VariableDensity/Scheme) proves Lemma 3.4 and goes from the scheme to encryption in the standard sense. Its largest part, `Time`, programs the word RAM and is needed only for the expected time.

## Where Lean and the paper differ

- The paper names no machine for the expected time *N*<sup>3 + *o*(1)</sup>. Here it is the word RAM with an infinite stream of random words, and its output has exactly the scheme's distribution. The Turing machines of `gives_public_keys` have a strict time bound, and so draw the secrets to within a negligible error.
- Lemma 3.4 and Proposition 3.6 require *N* to be large. They and the exact bound are stated here for every *N* ≥ 4. In the proposition, the two bounds on *w* already force *N* to be large enough.
- The "time" of an attacker is always the size of a circuit, in the conjectures of Boyle et al. too. The paper reads their Conjecture 6.3 for circuits that are given samples of *F*. The Lean formalization also derives the assumption from the version in which the circuits are given the variable-density matrix.
- The schedule is a little simpler. A phase consists only of sweeps to the left and back, one pair for each copy, and its last sweep does the (Rotation). In place of (Projection), the loop of pads is cut at one time. Comments in the files note smaller changes.
- The side remarks are not formalized. They are the simpler count of Section 2.7, which the two stacks improve on, and the comments on known attacks and other work. Only the reason behind the remark on chosen ciphertexts in Section 3.2 is proved: flipping every *c* flips the message (`flip_ciphertext`).

The project uses Lean 4.34.1 and Mathlib.

To check these proofs, run `python3 check.py pke-from-variable-density-lpn` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
