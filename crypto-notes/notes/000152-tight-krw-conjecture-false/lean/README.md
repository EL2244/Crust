# Tight forms of the KRW conjecture are false, in Lean

For every ε > 0 and infinitely many *m*, there is a non-constant *g* on 2<sup>*m*</sup> bits to whose depth no *f* on *m* bits adds more than ε*m*. So the conjecture, that D(*f* ⋄ *g*) ≥ D(*f*) + D(*g*) − loss for *f* on *m* bits and *g* on *n*, is false with a loss of *c* log(*mn*) + O(1), for *c* < 1. With any larger constant it is false for partial inner functions, and for total ones it collapses the polynomial hierarchy. This project proves these results, the other refuted rows of Table 1 and the examples of Appendix B. The main theorems hold for depth and for the logarithm of size alike.

The project uses Lean 4.34.1 and Mathlib. **Nothing is assumed** beyond Lean's three standard axioms. The algorithm of Cook and Mertz, the proofs of Groth and Sahai, the theorems of Spira and Yap, and the expander codes are all proved, here or in the shared library.

## What to read

[KRW/Definitions.lean](KRW/Definitions.lean) and [KRW/Statements.lean](KRW/Statements.lean), about 300 lines together, say what is proved. Beyond Mathlib, they rest on the shared library's definitions of De Morgan formulas and finite probability. Some statements also use its circuits, Turing machines and complexity classes, and one uses its communication protocols. Theorem 1.1 needs only the formulas. As in the paper, NC¹ is non-uniform, and the open forms of the conjecture occur only as premises of implications.

[KRW/Steps.lean](KRW/Steps.lean) defines puzzles, inversion and towers, and states the claims that the paper's front page makes on the way. As in the paper, its lower bounds for puzzles and chains are relative to the cost Δ(*u*) of inversion. They have force only if Δ(*u*) grows faster than *u*, which is not known, and the main theorems do not assume it. [KRW/Sanity.lean](KRW/Sanity.lean) tests the definitions: the measure of a composition lies between the maximum and the sum, the conjecture is true with a large enough loss, and short or shallow functions are no counterexample. In particular, `conjecture_of_large` shows that the refutations still apply when a constant is added to the loss, and when the inequality is required only for large *m* and *n*. The file finds the depth and size of parity as well.

For the proof, start at [KRW/Tight.lean](KRW/Tight.lean), which puts Theorem 1.1 together in twenty lines, and then [KRW/Logarithmic.lean](KRW/Logarithmic.lean).

| Paper | Theorem | Proved in |
|:-|:-|:-|
| Theorem 1.1 | `every_outer_function_is_almost_free` | Tight |
| Corollary 1.2, and the tight forms | `random_outer_function_falls_short`, `random_function_is_deep`, `tight_forms_are_false` | Tight |
| Theorem 1.3 | `any_logarithmic_loss` | Logarithmic |
| Theorems 11.1 to 11.3, and the middle of Table 1 | `weaker_hypotheses`, `composed_with_itself` | Logarithmic |
| Proposition 11.4 | `Fractions.minimum`, `everyInner_of_deep_outer` (lemmas) | Logarithmic/ |
| Proposition 14.1 | the parameter `M` of these theorems | |
| Proposition 14.2 | `larger_losses` | Logarithmic |
| Proposition 10.9 | `explicit_under_weak_conjecture` | Tight |
| Section 6, on P ⊄ NC¹ | `open_forms_separate`, `weaker_hypotheses_separate` | Separation |
| Theorem B.1, Remark B.7, Proposition B.8 | `elementary_example`, `explicit_example` | Elementary/ |
| Section 6, on *c* < 1/2 with XOR gates, monotone formulas and strong composition | `elementary_example_refutes` (a lemma) | Elementary/ |
| Inequality (1.2) | `between_max_and_sum` | Sanity |
| Lemmas 8.3(a) (in part), 8.6 and 11.5 | `inversion_is_at_most_quadratic`, `tower_is_one_inversion`, `conjecture_makes_inversion_deep` | Inversion/, Towers/ |
| Theorem 9.3, Proposition 9.11 and Lemma 9.9 | `maximum_instead_of_sum`, `opening_is_one_inversion`, `every_attack_inverts` | Encryption/ |
| Lemma 10.2(b) (in part), Propositions 10.3 and 10.5 | `chain_is_quick_to_check`, `chain_is_slow_to_open`, `maximum_on_chains` | Chains/ |
| Lemmas 8.3(c) and 8.5 | `of_program_le_Δ`, `IsTower.exists_program` (lemmas) | Inversion/, Towers/ |
| Lemma 9.4 | `nest`, `nonempty_nesting` (lemmas) | Encryption/ |
| Lemma 10.4 and Proposition 10.8 | `exists_remove_block`, `Chain.bounds_meet` (lemmas) | Chains/ |
| Lemma 12.2, and the rest of Section 12 | `GrothSahai.complete`, `sound`, `law_prove`, `complementable_of_shallow` (lemmas) | Certificates/ |
| Lemma 13.3 | `SelfComposition.balanced` (a lemma) | Outer/ |

## Where Lean and the paper differ

In the statements:

- Size counts the leaves that are literals. For every non-constant function, the least size agrees with the paper's.
- "A random function" means all but a fraction 2<sup>−*m*</sup> in a conclusion, and just half of all functions in a hypothesis.
- The paper gives Proposition 14.2 and the steps on puzzles, inversion and towers for depth, and they are proved here for size as well.
- The lemmas are proved as far as the theorems need them. For example, Lemma 8.3(c) is proved for oblivious programs, Lemma 9.9 for an attacker who is given just the puzzle, and Lemma 13.3 with a shallow certificate for the value of *F* in place of a circuit. Remark 8.4, that inversion is complete for ⊕L, the remark on hazard-free formulas and the cited example of Pudlák are not formalized.

In the proofs:

- The two cases of Theorem 1.1 are one argument by contradiction: if no *g* works, then towers are deep, so the scheme is secure, so a chain works.
- One calculus of formulas (Formulas/) serves both measures, and the cryptographic steps are ordinary hybrid arguments in it.
- The paper has a separate argument for the hypothesis (Minimum). Here the function of Section 13 serves for it as well.
- In the paper the Groth–Sahai proofs share a matrix with the puzzle. Here they have their own, so that their witness indistinguishability is a theorem by itself. One theorem, that a successful attacker certifies unsatisfiability, then serves Sections 12, 13 and 14.
- The problem that would separate P from NC¹ is inversion, where the paper evaluates towers.

To check these proofs, run `python3 check.py tight-krw-conjecture-false` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
