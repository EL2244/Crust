# One-way to hiding with constant loss, in Lean

If a quantum attacker tells two oracles apart with advantage Δ, then an extractor detects a query on which they differ with probability at least Δ/30.7. It needs a test for those inputs, but not the values the oracles take on them, and it seldom raises a false alarm. Given quantum random-access memory, it runs the attacker O(1) times on average. The proofs here cover this result, the paper's other rows of Table 1 and its bounds for the Fujisaki–Okamoto transform. No theorem is assumed. The project uses Lean 4.34.1 and Mathlib.

An extractor is a random program of gates, memory accesses, queries, tests and measurements, and its cost is counted from its text. It is chosen from the attacker's circuit, before the oracles, the secret and the encryption scheme.

## What to read

To trust the results, read [Statements](OneWayToHiding/Statements.lean) and the four files of [Definitions](OneWayToHiding/Definitions), in the order Circuits, Extractors, Walk, FujisakiOkamoto. Each has one or two hundred lines. Beyond Mathlib, they use only the states, gates and finite distributions of `Shared.Quantum.Definitions.States`, `Shared.Quantum.Definitions.Circuits` and `Shared.Probability.Definitions`. The definitions are tested in [Circuits/Sanity](OneWayToHiding/Circuits/Sanity.lean), [Transform/Sanity](OneWayToHiding/Transform/Sanity.lean), [Walk/TimeAverage](OneWayToHiding/Walk/TimeAverage.lean) and the end of [Walk/FalseAlarms](OneWayToHiding/Walk/FalseAlarms.lean).

To see why the main theorem is true, read [Walk/LeastSquares](OneWayToHiding/Walk/LeastSquares.lean) and [Walk/Detecting](OneWayToHiding/Walk/Detecting.lean). Every oracle lies between two mirrors, and by Pythagoras' theorem the flag measures the gap between them.

| Paper | Statement | Folder | Main steps |
|-|-|-|-|
| Theorem 10.2, for any unitary blocks | `ConstantLoss` | Walk | `gap_le_mirrors`, `mirrors_eq_flagged`, `flagged_le` |
| Theorem 10.4, likewise | `LogarithmicLoss` | Walk | `minimum_double`, `minimum_pass_le` |
| These with Proposition 11.1 (Theorem 1.1) | `DetectingCircuit`, `FindingCircuit` | Memory | `Fetch.around_mulVec`, `run_zeros` |
| Table 1 and Section 5: O(1) runs | `ConstantOverhead` | Memory | |
| Corollary 11.4 | `WithoutMemory` | Line | `run_eq_three`, `walk_on_line` |
| Theorem 12.2(a) | `MeasuredRun` | Measured | `gap_le_caught` |
| Corollaries 12.5 and 12.8 | `WithoutTest`, `UnpredictableSet` | Measured | `gap_le_weight` (Theorem 12.2(b)), `caught_le_weight` (Lemma 12.7) |
| Proposition 12.6 | `TestIsNeeded` | Grover | `exists_attacker` |
| Corollary 13.3 and Remark 13.4 | `AmplifiedSegment` | Segments | `sqrt_potential_watched` (Lemma 12.3(a)), `gap_le_total`, `total_le` (Theorem 13.2) |
| Lemma 14.3 | `WeakMeasurements` | Weak | `Run.pairing`, `exists_ladder`, `exists_law_bothWays` |
| Corollary 14.5 | `ForwardsOnly` | Weak | `Run.schwarz_pick`, `exists_law_forwards` (Lemma 14.4) |
| Theorem 15.5 and the remark after it | `TransformByWalk`, `TransformInStrictTime` | Transform | `realGame_close`, `ccaAdvantage_le`, `reports_le_cpaAdvantage` |
| Theorem 15.6(a) to (d) | `TransformByMeasuredRun`, `TransformBySegment`, `TransformOneWay`, `TransformDeterministic` | Transform | the same |

The statements for the transform cover both of its forms, and so include Corollary 15.7.

## Where Lean and paper differ

**The model.** A gate is any unitary on at most three qubits, and an extractor may use gates that the attacker does not. A memory access costs one gate. The walk uses many arrays, as in Section 11.1, and each is a list of qubits wired in advance. The further factor O(log T) that Section 5 gives for a single conventional array is not formalized. Her circuit is fixed. Her input, coins and classical preprocessing are in her initial state, whose preparation is not costed. The statements say that a cheap program exists, and do not count the time to draw it or write it down, so the reductions are non-uniform. For the transform, the reductions have random functions of their own, as in Definition 15.3, and the prices of a simulated query and a test are parameters, as in Definition 15.4.

**Proposition 11.1.** She may query on any wires. In exchange, a query must cost at least two gates for each of its qubits, and her own array is counted four times instead of twice. In place of one controlled query, a step makes a plain query and a *side query*, which in the transform is a decapsulation. She may also use further kinds of gate, each of which adds 24h gates to a step. So the constant in "O(1) runs" depends on her finite set of gates; as in the paper, a query must cost as much as a test and lg n gates. Theorem 15.5 is stated together with this count, so its attacker has at most one array.

**Corollary 11.4** counts gates and queries but not qubits. Its proof takes another route, three walks on short intervals and a Beneš network, and has the constant 100 in the exponent. So the Lean confirms the corollary as an asymptotic statement, but neither the explicit formula of Lemma 11.3 nor its printed proof.

**Sections 12 to 14.** A run is her circuit with five gates and up to two tests added for each query. The inner lemmas are proved in the forms that the statements need. W is summed over single queries, which can only make it larger. Lemma 12.3 is stated for the measured run through a piece of her circuit. Theorem 13.2 has M = s + 1, and it has d + 2s, not d + 1, because a cut may divide a layer. Lemmas 14.3 and 14.4 give one law on the strengths of measurement. In place of the uniform real number of Corollary 14.5 there is a finite grid, with the same constant. Proposition 12.6 is stated in the form of its consequence for extractors with one oracle and no test. The amplified segment finds the input at the cost of detecting it, which is a little better than Remark 13.4.

The simulations, and the earlier lemmas that the paper quotes for comparison, are neither formalized nor used.

To check these proofs, run `python3 check.py o2h-constant-loss` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
