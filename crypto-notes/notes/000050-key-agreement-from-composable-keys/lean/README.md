# Key agreement from a cipher whose keys compose: the Lean proofs

The main theorem is `KeysThatCompose.main_theorem`. If the permutations of *n* letters act efficiently on blocks, and no circuit of polynomial size finds a working key from 161*n* random known plaintexts, then key agreement exists. The parties are probabilistic polynomial-time Turing machines, and the attackers are Boolean circuits. The other rows of Table 1 are proved too, with their numbers of messages, and so is the theorem that a proof can be run as a protocol. No result from the literature or from another note is assumed.

## What to read

To trust the main theorem and Table 1, read `Definitions.lean` and `Statements.lean` in `KeysThatCompose`, about 180 lines together. Permutations, groups and actions are Mathlib's, and the definitions of probability, circuits, polynomial time and key agreement are in the [shared library](../../000017-index-of-encryption-and-complexity-notes/lean/shared/Shared). The folders `Definitions` and `Statements` add the logic of cosets, keys from other groups, and Section 5.

To see why it is true, start at `Main.lean`, or at `OneOrbit.lean` for the easier protocol. `Solvable.lean` is a short example of designing a protocol by writing a proof.

| Paper | Lean, in the namespace `KeysThatCompose` |
|-|-|
| Theorem 1.1 | `main_theorem` |
| Theorem 10.1, with the bound on messages of Table 1 | `linearly_many_pairs` |
| Corollary 6.3, all three rows | `two_samples`, `two_samples_for_even_keys`, `two_samples_for_nilpotent_keys` |
| Theorem 6.4 and its two halves | `agreement_unless_keys_are_found`, `agreement_unless_keys_are_compared`, `comparing_keys_finds_them` |
| Table 1, second row | `one_orbit` |
| Table 2 and Theorem 7.3 | `rules_are_sound`, `running_a_proof` |
| Corollary 7.4 | `five_samples` |
| Section 4, *n*/2 plaintexts are too few | `half_as_many_plaintexts_as_letters` |
| Section 5, the three rules and the ideal model | `three_rules`, `efficient_rounds_suffice`, `random_names_resist_key_recovery` |
| *Steps on the way* | |
| Section 2.2, the walk | `Staircase.cancellation`, `keyAgreement_of_staircase` |
| Section 2.3, two cycles cancel | `Comparing.cycles_cancel_iff` |
| Section 3.1, the small theorem | `Counting.some_mark_is_hidden_without_a_key` |
| Theorem 6.1, for permutations | `keyAgreement_of_diffieHellman`, `Pairs.exists_descent_by_swaps` and `_by_cycles` |
| In place of Lemmas 7.2 and 8.1 | `Logic.Derives.valid`, `Derivations.Round.Valid.hide` and `.hold` |
| In place of Lemma 8.2 | `Derivations.Runnable.keyAgreement`, `commitsUnderMarks_opening` |
| In place of Lemma 9.1 | `Counting.valid_derivation`, `.first_true`, `.reveals_derivation` and `.rounds_le` |
| Lemmas 10.2 and 10.3, Section 10.4 | `rarely_not_full`, `ties_are_rare`, `Reduction.eavesdropper_recovers_keys` |

`Sanity.lean` tests the definitions. The substitution cipher resists key recovery from *n*/2 known letters and is broken from 161*n*. It is pseudorandom on two letters up to 2/*n* but not below 1/(2*n*), and its even keys can be compared. In the ideal model, 2√(*n* · *n*!) queries always find the key. Parties who send no message do not agree on a key. A literal that is true at every block looks true, and a refuted one cannot be derived from true ones.

## Where Lean says less

Theorem 1.1 is proved as printed. For the quantitative results (6.1, 6.3, 6.4, 7.3, 7.4, 10.1 and 10.2):

- The numbers of messages are the paper's, but running times and losses of security are only shown to be polynomial. In particular the exponent 1/4 of Theorem 10.1 is not checked. Of the number of pairs in Theorem 6.4, only the part that comes from Steps 2 and 3 is checked: 6400 *n*² *S*² log *n* pairs for an advantage of 1/*S* in comparing keys. We state the conclusion of Lemma 10.2 about full tuples, with 161*n* pairs instead of 101*n*.
- In `running_a_proof`, rules that are applied in parallel start together, and the next line waits for the slowest (see `Logic.Step`). Theorem 7.3 lets one rule start while another is under way, so some derivations take fewer messages in the paper than here. The numbers of messages in Table 1 and Corollary 7.4 are not affected.
- Security is claimed only against eavesdroppers of size at most 2<sup>*n*/*c*</sup>, for a constant *c* that may depend on the cipher (see `AsLongAs`), since the formal parties round their draws to within 2⁻ⁿ. The paper's bounds have no such limit, which matters for a cipher that is secure up to √(*n*!).
- The cipher has to run in polynomial time, whereas Sections 6 and 7 allow any action. The statements say only that some protocol or circuit exists. They leave out the paper's clauses that the parties use blocks only by encrypting and comparing them, and that the reductions call Eve and the cipher as black boxes.
- The parties' error is shown to be small as long as the cipher is secure. The paper bounds it unconditionally.
- Key agreement is claimed for all large *n*, so the caption of Table 1, about how large *n* must be, is not checked. (The formal proof of the third row leaves more slack and needs about 2¹²² letters.)
- Since the parties are uniform, a public block has to be computed or drawn in polynomial time, and other groups of keys come one for each *n*, with no random setup (`EfficientGroups`, `DrawableMasks`).

The attacks that Section 5 sketches or cites are not formalized: the birthday attack, chosen plaintexts, linear ciphers, and the argument against black-box constructions. The lower bound in the ideal model is for attackers with no advice about the names.

## Where the proof takes another route

- One construction of Alice's answers serves for every rule and for thresholds. The main theorem and `running_a_proof` both use it. The first is not a case of the second, whose formulas have no thresholds.
- The counting derivation makes the paper's inferences about symmetries and also parks its cars in batches, but the printed bookkeeping of Section 9 is not what is checked here. Where the paper pushes the parked cars up, the formal lot is longer and each batch enters one row further down. A parked car keeps its literal *Z*, every line is one threshold over all spots and all cars, and a single rule takes the place of those in Section 8.2. The size of a line is only shown to be polynomial.
- In Section 10, Yao's XOR lemma replaces the search for completions, one scan replaces the procedure Find, a count of patterns replaces the quantiles of Lemma 10.2, and Lemma 10.3 has another proof of the same bound. The solvers of Lemma 10.2 and Section 10.4 are shown to succeed with probability 3/5, where the paper has about 0.55 and 0.9.
- Keys act on the left, connectives are binary, and regrouping is free. `running_a_proof` starts from any formula and ends with any efficient test that refutes the last line.
- In the formal statements for Sections 6 and 7, the public block may be random, and draws need only be approximate (`Drawable`). The bound in the ideal model is explicit, and the protocol for nilpotent groups, which the paper cites, is given in full.

## Checking

To check these proofs, run `python3 check.py key-agreement-from-composable-keys` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
