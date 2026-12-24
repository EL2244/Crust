# Grover's search is almost optimal against iterated Even–Mansour, in Lean

The paper's four main theorems are proved here, each in the Q1, Q2 and full-codebook models, together with the consequences that the paper draws from them. So is Grover's attack, which gives "almost optimal" its meaning. **Nothing is assumed.** The proofs use Lean 4.34.1 and Mathlib, and only the three standard axioms.

## What to read

[Definitions](QuantumEvenMansour/Definitions.lean) has the cipher, the three kinds of attacker and the two security games. [Statements](QuantumEvenMansour/Statements.lean) has the theorems. Together they are about 240 lines. Beyond Mathlib, they use only the shared library's states, measurements and query algorithms (`States`, `Mixed` and `Queries` in `Shared.Quantum.Definitions`).

| Paper | Statement | Theorem |
|---|---|---|
| Abstract: eleven rounds, or five with classical queries to the cipher | `ElevenRounds`, `FiveRounds` | `eleven_rounds`, `five_rounds` |
| Theorem 1.1, a single key | `SingleKey` | `single_key` |
| After it: Grover's search succeeds with probability Ω(q²/M), and above 1/3 with 2r√M queries | `GroverSearch`, `GroverBreaks` | `grover_search`, `grover_breaks` |
| Theorem 1.2, independent round keys, with the paper's constants | `IndependentKeys` | `independent_keys` |
| After it: the exponent s/(s+2), and 2⁷² queries at 128 bits | `IndependentKeysExponent`, `IndependentKeys128` | `independent_keys_exponent`, `independent_keys_128` |
| Theorem 10.1, adjacent keys | `AdjacentKeys` | `adjacent_keys` |
| Theorem 10.2, a single key and more rounds | `SingleKeyMoreRounds` | `single_key_more_rounds` |
| After it: the factor n<sup>3/4</sup>, and no loss for shorter keys | `FullLengthKeys`, `ShortKeys` | `full_length_keys`, `short_keys` |

The definitions are tested from both sides. Attackers are not too weak. [Measuring](QuantumEvenMansour/Measuring.lean) matches, with as many queries, any algorithm that measures, tosses coins and chooses each step by all that it has seen. In each model they can run Grover's search, and in [Examples](QuantumEvenMansour/Examples.lean) two superposition queries win the distinguishing game on one round. And the Q1 attacker, the only kind of algorithm in the statements that is defined here, is not too strong: [Hierarchy](QuantumEvenMansour/Hierarchy.lean) simulates it by a standard query algorithm with as many queries.

## The proof

[Main](QuantumEvenMansour/Main.lean) derives the security theorems from the two bounds in [Bounds](QuantumEvenMansour/Bounds.lean). Each part below has a folder, and most have a top file of the same name, which is the place to start.

| Part | Idea | Paper | Lean |
|---|---|---|---|
| Basic | Paths, swaps, Laplacians, databases and chains. | Sections 6, 7, 11.1 | `twist`, `laplacian`, `compress`, `Long` |
| Reductions | Every model reduces to two segments, and Q1 also to a cycle. | 6.2, 8.2 | `GapAtMost.advantage`, `GapAtMost.keyRecovery`, `gapAtMost_of_twoSegments` |
| Majority | The vote is reversible, makes the lie true, and avoids the rounds that have been seen. | (2.2), 7.3 | `vote_three`, `vote_three_of_alike`, `expect_majorities_sq`, `majorities_mul_ends`, `commutator_eq_zero_of_unseen` |
| TwoSegments | The votes turn the ideal world into the real one, and almost commute with queries. | 8.3, 8.4 | `expect_density_mul_commutator_sq_le`, `Approximation.secure` |
| Independent | With independent keys, a tie is an accident. | 9.1, 9.2 | `IsFrame.roundBound_laplacian`, `expect_influence_le` |
| Embedding | Databases stand for functions of the permutations. | 6.4, 6.5 | `expand_bounded`, `expand_query`, `expand_restrict` |
| BadKeys | Cuckoo hashing picks the bad keys. | 11.3, 11.5, 11.6, 11.9 | `exists_goodRule`, `weight_dense_le`, `card_linked_le`, `nullity_growth` |
| Ties | For the other keys, ties are rare. | 12.4 | `expect_component_sq_le`, `expect_risk_le` |
| Cycle | With classical queries, only the answers that were given need to come true. | Section 13.2 | `Tracking.secure` |
| Dependent | The parts are put together. | 13.1 to 13.4 | `gap_of_dependent`, `segments_follow`, `cycle_classicalError`, `cycle_queryError` |
| Grover | The matching attack: the shared library's amplitude amplification, run on the attacker's own oracles. | Section 1 | `grover_search`, `grover_breaks` |

## Differences from the paper

In the statements:

- The query register has no idle symbol ⊥. [Idle](QuantumEvenMansour/Idle.lean) proves that, for r ≥ 1, an attacker is no weaker without it.
- Theorem 1.2 is also stated for the Q1 model. In its two consequences the key is the list of all the round keys.
- Where the paper says that a cipher is secure against some number of queries, we bound the advantage by 1/3, by 0.31 at 128 bits, or by any constant in `FullLengthKeys`.
- `GroverSearch` spells out the conditions r ≥ 1 and q² ≤ M. `GroverBreaks` adds a constant probability of success, for M ≥ 64.
- The other attacks and bounds that the paper cites, such as key recovery on one round with Simon's algorithm, are not formalized.

In the proofs, the lemmas match the paper's only up to constants. The hidden constant of Theorem 13.1 (`gapConstant`) is much larger than the paper's proof would give: about 2<sup>291</sup>, 2<sup>206</sup> and 2<sup>501</sup> for Theorems 1.1, 10.1 and 10.2. Given the constants chosen in the proofs, `ElevenRounds` and `FiveRounds` cover a first query for blocks of about 1200 bits or longer.

- Amplitudes are real and queries change only signs, so each estimate concerns one real function. Marked queries are not needed.
- Paths carry uniform labels, so that a swap does not depend on the key. This removes the average over pairs of involutions in Section 8 and the third path in Lemma 13.4.
- Theorem 1.2 uses Kim's embedding, which the shared library proves. The other three theorems use an explicit formula, `expand`, in place of its adjoint. We bound its norm by a constant where the paper has 1. One inequality for it replaces the tests of Definition 12.1 and Lemma 12.3.
- The overflow of the hash table is defined by Hall's formula, and supermodularity replaces the matroid. Lemma 11.5 has 16/N instead of N⁻⁴, and that is enough.
- One argument covers both cases of Lemma 11.9, and one covers the three tests in Proposition 12.4.

To check these proofs, run `python3 check.py even-mansour-grover-optimal` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
