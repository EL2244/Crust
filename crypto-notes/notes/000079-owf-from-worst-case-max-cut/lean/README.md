# A one-way function from worst-case Max-Cut, in Lean

The results of the paper, Theorems 1.1, 7.2 and 10.1, are proved here end to end, both for Boolean circuits and for
word-RAM programs. Costs are numbers of gates and of machine steps. The first statement to read is
`OneWayFunctionsFromMaxCut`: if Max-Cut with *N*-bit weights needs time 2<sup>0.906*N*</sup> in the worst case, for all
large *N*, then subexponentially secure one-way functions exist. `Headline` names the function, which is exactly that of
Construction 8.2. The project uses Lean 4.34.1 and Mathlib.

The bound ω ≤ 2.372 on the exponent of matrix multiplication is the one published result used without proof. It appears openly as a hypothesis, and only the numerical values need it. Theorems 7.2 and 10.1 hold for the true ω. With Strassen's
algorithm, which is proved, they give the exponent 0.969 in place of 0.906.

## What to read

To trust the theorems, read `Definitions/Function`, `Definitions/Hardness` and `Statements` in `MaxCutOneWay`, about 370
lines. Besides Mathlib, they rest on the problems and the two models of the companion project `merkle-puzzles-from-3sum-apsp`
(`Definitions/Algorithms` and `Problems`, and one line for the least prime), and on the shared library's definitions of
finite distributions, circuits, machines, one-way functions and ω.

| Paper | Statement | Proof |
|:-|:-|:-|
| Front page | `OneWayFunctionsFromMaxCut`, and `…ByStrassen` | `one_way_functions_from_maxCut`, and `…_by_strassen` |
| Theorem 1.1, with at most *N*<sup>651</sup> input bits for large *N* | `Headline` | `headline` |
| Section 2, the verifier of time 2<sup>0.896*N*</sup> | `NoLargeCutIsProvable` | `no_large_cut_is_provable` |
| Section 5, the threshold and *N*<sup>17</sup> | `Threshold`, `ShorterInputs` | `threshold`, `shorter_inputs` |
| Trying every cut, or every secret | `ExhaustiveSearchSolves`, `ExhaustiveSearchInverts` | `exhaustive_search_solves`, `exhaustive_search_inverts` |
| Section 6, Williams's algorithm | `ShortWeightsAreEasy` | `short_weights_are_easy` |
| Theorem 7.2, and the padding after it | `OneWayFromCuts`, `UsualForm` | `one_way_from_cuts`, `usual_form` |
| Theorem 10.1, and the remark after it | `OneWayFromCliques`, `StandardFormFromCliques` | `one_way_from_cliques`, `standard_form_from_cliques` |
| Sections 1 and 10, cliques are hard if cuts are | `CliquesAreAsHardAsCuts` | `cliques_are_as_hard_as_cuts` |

The introduction asks for a best cut (`findMaxCut`), and Definition 7.1 only for its weight (`maxCut`). The front page,
Theorem 1.1, `ShorterInputs`, `ExhaustiveSearchSolves` and `CliquesAreAsHardAsCuts` are stated for both tasks. Theorem
7.2 and its padding are stated for the four problems of Definition 7.1, as in the paper.

The attacks show that the two models can compute what they should. The folder `Sanity` shows that they cannot cheat: in
both, `maxCut` needs at least linear time, and some problems are as hard as the theorems assume. It also shows that the
function's input is a plain string of bits, that the attacker sees all of its output, and that Φ is the reduction modulo
the masks of (3.1). Every circuit is an attacker, and so is every program that halts in time, whatever it prints. Some
functions meet the definitions of one-wayness and broken ones fail them: for every ε > 0, attackers of cost
2<sup>ε*N*</sup> invert the function once its values are removed.

## The proof

`Reduction` puts the paper's idea together in four steps, and `Cuts/Security` shows where the exponent comes from.

| Paper | Files | Main lemma |
|:-|:-|:-|
| Lemma 9.1: an attacker solves one random puzzle | `Reduction/Yao`, `Reduction` | `Broken.hasInverter` |
| Section 4: a lucky retry is almost a fresh puzzle | `Reduction/Retries` | `lucky_retry_is_fresh`, `retries_find` |
| Section 3: with masks, the inverter lists the false positives | `Reduction/Listing` | `listing_complete` |
| Section 3.3: counting modulo the masks | `Reduction/Counting` | `count_candidates` |
| Lemma 9.2: count, list and compare | `Reduction/Comparison`, `Reduction` | `Broken.zeroWeightClique` |
| Lemma 9.3: a cut is a clique | `Cuts/ToCliques` | `DecidesCliques.solvable` |
| After Definition 7.1: finding a best cut | `Cuts/Finding` | `reduces_lastMaxCut` |
| Proof of Theorem 7.2: letting *k* grow | `Cuts/Parameters`, `Cuts/Security` | `Admissible.solvable` |
| Section 8: the function takes polynomial time | `Function/PolyTime` | `Parameters.Computed.f` |

The facts about Φ and the calculus of costs are imported from `merkle-puzzles-from-3sum-apsp`, where they are proved. `Background/Costs`
opens with the few words of that calculus that the proofs use. None of this has to be trusted.

## Where the Lean differs from the paper

**The statements.**

- ω is the usual exponent, defined by tensor rank over the rationals. Section 7 would also accept a smaller exponent
  that circuits of another kind might reach.
- The size of a circuit does not count its inputs and outputs, and a randomized circuit tosses fair coins. A program
  draws a random word in one step, and a program for the problem has time *T* rather than *O*(*T*). These conventions do not move the threshold, and `one_way_functions_exist_above` states the front page for every exponent between the threshold and 1.
- Theorem 10.1(a) assumes hardness only for deterministic circuits. As in that theorem, the problem is to decide whether
  there is a clique, with *n* vertices in each part.
- The padded function and the function of Theorem 10.1 are only said to exist. They preserve length, in place of the
  prefix 1<sup>*n*</sup>0.

**The proofs.** Lemmas 9.1 to 9.3 are proved for parameters that grow with the length, with the exponents of their costs
and a negligible error, and without the printed factors of lower order. An inverter for Φ succeeds with probability 1/20
in place of 1/8. Each file says where it takes another route. The main places are these.

- The retries are analysed by random colourings and Jensen's inequality, in place of Shearer's.
- Long weights are reduced modulo a random number rather than a random prime.
- Williams's algorithm keeps track of the weights by digits and carries, not by polynomials.
- The function of Theorem 10.1 has simpler parameters, among them a base of about log *n*.

**Not formalized** is what the paper only cites or discusses: the NP-hardness of Max-Cut, the barrier, Grover's search,
the reductions to shortest paths and to hypergraphs, the end of Section 6, and the time for cliques with short weights.

To check these proofs, run `python3 check.py owf-from-worst-case-max-cut` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
