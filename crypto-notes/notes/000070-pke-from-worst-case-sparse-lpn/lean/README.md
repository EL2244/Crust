# Public-key encryption from sparse LPN with a worst-case matrix, in Lean

Unless one small circuit solves sparse LPN for every matrix, there is public-key encryption that is secure against chosen
ciphertexts. Subexponential hardness also gives indistinguishability obfuscation. Both are proved here for *N*<sup>σ</sup> rows,
where σ exceeds the golden ratio at constant noise, and exceeds 1 at low noise. The paper's assumption is the only hypothesis, and
what the paper quotes from our other notes is imported with its proof. The project uses Lean 4.34.1 and Mathlib.

## What to read

The main theorems can be read in [Definitions](WorstCaseLpn/Definitions.lean) and [Statements](WorstCaseLpn/Statements.lean), which come to about 135 lines. These files draw on the shared library for distributions, circuits, Turing machines, noisy equations, encryption and obfuscation, and on Three XORs for one definition, `AlmostPerfectObfuscationExists` in its `Paper/Definitions`. The main steps are stated in [Statements/Steps](WorstCaseLpn/Statements/Steps.lean), with further definitions in [Definitions/Labels](WorstCaseLpn/Definitions/Labels.lean). These two files get the instances of the hint problem, and the full list of conclusions, from `Paper/StatementsInFull` in Three XORs.

[Sanity](WorstCaseLpn/Sanity.lean) tests the assumption. It follows from the paper's, and from the usual one about random matrices
whose rows are uniform lists of *k* positions. In both of its forms, it is true of very small circuits and, at the parameters of the
headline, false of unbounded ones. Without noise, Gaussian elimination refutes it in polynomial size. The hint problem of
Theorem 5.4 is not hard against unbounded circuits either, and they find the key of Proposition 8.1 once a label
is a little longer than the logarithm of the key's length. The branching programs of Section 6 have small circuits, and the AND
gate of Section 2 cannot do without its dissenter.

[Shares/Simulation](WorstCaseLpn/Shares/Simulation.lean) contains the idea of the proof: real equations are hidden among made-up ones. [Counting](WorstCaseLpn/Counting.lean) connects the parts and finds the golden ratio, and [Main](WorstCaseLpn/Main.lean) concludes.

| Paper | Lean | Proved in |
|-|-|-|
| The headline, with *N*<sup>1.62</sup> rows | `Headline` | Main |
| Theorem 1.1, for rows that list *k* positions and for rows with *k* ones | `MainTheorem`, `MainTheoremOnMatrices` | Main |
| Theorem 5.2, and its form with all the conclusions of Three XORs | `ExactTheorem`, `AllConclusions` | Main |
| Corollary 5.3 | `AnyDistribution` | Main |
| Corollary 5.3 for rows with *k* ones and all large *N*, and for the assumption of Ragavan, Vafa and Vaikuntanathan (their Definition 7, over **F**<sub>2</sub>) | `OrdinaryMatrices`, `encryption_of_good_part` | Main |
| Theorem 5.4, Corollary 5.5 | `CircularSecurity`, `HintProblemIsHard` | Circular |
| Lemma 5.6 | `HardDistribution` | HardMatrix |
| The AND gate, Lemma 6.2 | `and_by_four_voters`, `compiles` | Votes |
| Lemma 7.1 | `many_bases` | Blocks/Bases |
| Lemmas 7.2, 7.3, 7.4 | `split_bit`, `recovery`, `simulation`, with the costs in `hasCirc_recover` and `isAffine_reduction` | Shares/, Labels/Security |
| Proposition 8.1 | `KeyComputesItsLabels` | Labels, Counting, Circular |
| Lemmas 8.2, 9.1 | `gives_chain`, `stretches_once`, `stretches_repeatedly`, `exists_shuffle` | Masks, Masks/ |
| Lemma 10.1(a), and Lemma 6.1 of note 000029 on random matrices combined with the hybrid argument of Lemma 10.3 | `sums_amplify`, `rounding_replaces_noise` | RandomMatrices |
| Lemma 10.1(b) and Proposition 10.2, stated only in combination with the results of Three XORs that Section 10.3 uses | `hint_of_planted`, `encryption_of_hint`, `obfuscation_of_hint` | ThreeXors |
| Lemma 10.3 | `gives_generator` | Generator |

## Differences from the paper

- We assume a little less, because the probabilistic circuits in the assumption have only fair coins. (Those that attack the hint problem are as in the paper.) The noise rate may be any real function that is at most a rate of Theorem 1.1.
- "Unless a circuit solves the problem" means for infinitely many *N*, as in the introduction.
- The statements say that schemes exist, as Turing machines without advice, and a message is one bit, as in Theorem 5.2. (As in
  Three XORs, two of the further obfuscators in `AllConclusions` are families of circuits.) They do not say which scheme the proof
  uses, or bound the degree of its running time.
- The lemmas have the forms that this proof needs, with looser polynomial losses. For instance, Lemma 5.6 loses a factor
  *N*<sup>*c*</sup> for some constant *c*, where the paper has 5, and the *N* of our Proposition 8.1 is a power of the paper's.
- Lemma 7.3 bounds the size of a circuit in place of the running time. Its evaluator works in rounds, one more than there are
  gates, and further rounds would change nothing (`rounds_eq_recover`). In Lemmas 6.2, 7.4 and 8.2(b), what the paper computes
  from the programs or from the majority circuit is fixed in advance. Lemmas 6.2, 8.2 and 9.1 say that an encoding, a chain or
  masks exist, without naming the paper's. Lemma 10.3 assumes hardness for a range of lengths.
- Lemma 10.1, Proposition 10.2 and the hybrid argument of Lemma 10.3 adapt proofs of our other notes to any distribution. We reuse
  the Lean proofs of those notes and of the shared library. For Proposition 10.2 we join the steps of the proof in the project of
  Three XORs, which gives more conclusions than that of the note on random matrices.
- The distributions of Lemmas 5.6, 7.2 and 10.3 and of Proposition 8.1 may have any real probabilities, where the paper's are
  rational. A second minimax argument makes them rational when Three XORs needs it.
- Lemma 7.1 is proved by a local search, without matroid theory, and one reduction serves for both kinds of noise. The opening
  comments of the files note smaller changes of route.

The known attacks and the other cited work in Section 4 are not formalized, and no proof uses them.

To check these proofs, run `python3 check.py pke-from-worst-case-sparse-lpn` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
