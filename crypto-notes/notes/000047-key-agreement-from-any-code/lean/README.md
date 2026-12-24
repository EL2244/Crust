# Key agreement from any one hard code, in Lean

All three rows of the paper's Table 1 are proved here end to end, in Lean 4.34.1 with Mathlib. The running times and sizes in the statements are those of Turing machines with fair coins, or of circuits. The main theorem and Theorem 12.1 assume nothing beyond Lean's three standard axioms. The other results have published theorems of Babai, Luks and Maróti as named hypotheses.

## What to read

To trust the results, read [Definitions](AnyHardCode/Definitions.lean) and [Statements](AnyHardCode/Statements.lean), about 300 lines. The second row also needs [Definitions/Advice](AnyHardCode/Definitions/Advice.lean), about 100 lines, which states its three hypotheses. These files rest on Mathlib and on the shared definitions of probability (`Law`), machines (`Coded`, `PolyTime`, `Samplable`), circuits (`Bits`, `Faithful`, `HasCirc`, `HasRandomCirc`, `HasOracleCirc`), protocols (`Protocol`, `KeyAgreementExists`) and the span of a matrix (`ofGenerator`). The quantum statement needs [Definitions/Quantum](AnyHardCode/Definitions/Quantum.lean) and the shared `HasQCirc` as well. [Examples](AnyHardCode/Examples.lean) and the folder of that name test the definitions.

| Paper | Statement | Hypotheses |
|-|-|-|
| Theorems 1.2 and 6.1: every code with p > n, with O((np)^8) messages and O((np)^41) bits | `EveryCode` | none |
| Corollary 6.2(a): one hard code | `OneHardCode` | Babai's algorithm for graphs |
| The remark after Theorem 1.2: quantum attacks | `QuantumEavesdroppers` | the same |
| Corollary 6.2(b): sampled codes | `SampledCodes`; in textbook terms, `KeyAgreementFromCodes` | the same |
| Theorem 11.2: a protocol or a solver | `SecureProtocolOrSolver` | Babai's algorithm for strings, and Maróti's bound on primitive groups |
| Corollaries 11.3 and 11.4: advice, and the worst case | `OneHardCodeWithAdvice`, `KeyAgreementFromWorstCase` | these two, and Luks's algorithm for stabilizers of subspaces |
| Theorem 12.1: exponential hardness, with Õ(n²) messages and Õ(λσn^6.5) bits | `ExponentiallyHardCode` | none |

For strings we assume only that isomorphism can be decided, and this [implies](AnyHardCode/Examples/Graphs.lean) the hypothesis for graphs. Luks's algorithm is assumed only for solvable groups of masks, a case that Theorem 1.4 of Luks and Miyazaki also covers.

## The proof

A *derivation* `A ⊢ B` is a list of exchanges between Alice and Bob that leads from one way of writing a secret to another. A *refutation* is a derivation that ends with the secret in the clear, as in the staircase on the front page of the paper. [Main](AnyHardCode/Main.lean) explains the other words and the notation. The steps below are put together in [EveryCode](AnyHardCode/LargeField/EveryCode.lean) for Part II, in [Descent](AnyHardCode/Advice/Descent.lean) for Part III, and in [Exponential/Main](AnyHardCode/Exponential/Main.lean) for Part IV.

| Part | Step | Paper | Lean |
|-|-|-|-|
| II | Averaging refutes the first line | Lemma 8.1 | [`averagingStep`](AnyHardCode/LargeField/Averaging/Step.lean), [`staircase`](AnyHardCode/LargeField/Staircase.lean) |
| | A refutation runs as a conversation | Construction 9.1, Lemma 9.2 | [`exists_protocol_of_refutation`](AnyHardCode/Protocol/Cancellation.lean) |
| | Eve splits colors until the graph determines the code | Lemma 9.3 | [`plant_splits`](AnyHardCode/LargeField/Tests.lean), [`exists_solver_of_tests`](AnyHardCode/LargeField/Solver.lean) |
| III | Highly transitive symmetries can fix almost all points | Lemmas 11.5 to 11.7 | [`fixPoints`](AnyHardCode/Advice/Derivation/Transitivity.lean) |
| | A group that is not solvable has labels and a supplement | Lemma 11.10 | [`exists_plan`](AnyHardCode/Advice/Plan.lean) |
| | Commutators derive each label from cosets of small index | Lemma 11.11 | [`deriveLabel`](AnyHardCode/Advice/Derivation/Chain.lean) |
| | Eve shrinks the group until it is solvable | Step 4 of Section 11 | [`exists_descent`](AnyHardCode/Advice/Descent.lean) |
| IV | An exponentially hard code has a false symmetry | Sections 15 and 16 | [`eventually_falseSymmetry`](AnyHardCode/Exponential/FalseSymmetry/Main.lean), with lemmas from the project `key-agreement-from-symmetric-actions` |
| | A random layout finds it | Sections 12 and 16 | [`active_and_hides`](AnyHardCode/Exponential/Layouts/Main.lean) |
| | Deriving a 3-cycle refutes it | Theorem 13.1 | [`deriveCycle`](AnyHardCode/Exponential/Cycle/Stages.lean), [`deriveCycle_costs`](AnyHardCode/Exponential/Cycle/Sizes.lean) |
| | A refutation runs at linear cost | Theorem 14.1 | [`exists_protocol_at_linear_cost`](AnyHardCode/Protocol/Tracks.lean) |

The Lean follows the plan of the paper but uses variants of its protocols, so it checks the theorems and not every lemma or count as the paper states them. The main changes follow.

- All three parts use the same calculus, which works over any finite field. The solver of Part II also guesses masks at random, and this covers tiny advantages.
- In Part III the solver searches among the groups above stabilizers of two points, and needs no structure forest. The kernel of an action onto a large alternating group is the intersection of the pointwise stabilizers of its two halves, and this fact takes over the role of the 3-cycles of Lemma 11.7, and of Lemma 11.8. The loop that generates a small group runs for as many rounds as the group has elements, which [suffices](AnyHardCode/Advice/Algorithms/SmallGroups.lean).
- In Part IV a layout has thirteen anchors, and Bob reads the last line with a coarser invariant than the one in Lemma 12.3. The solver takes its colors from all small distinguishers rather than from Eve, and it needs Theorem 15.1 only for small color classes. Theorem 14.1 has an extra term that is quadratic in the number of rounds; this term does not affect Theorem 12.1.

## Where the statements differ from the paper's

The converse in Section 5 is not formalized. Nor is the fact that the advice of Part III can be computed from one subgroup. Here the advice is a string, and the parties are two machines that take time polynomial in its length. In Corollary 11.3 Eve is chosen after the advice, so showing it to her [changes nothing](AnyHardCode/Examples/Advice.lean). As in the paper, the claims of Section 11 about an Eve of size S have content only when S exceeds the parties' work: the same file proves that the sum of 2S + 2 public coins is hidden from her. In Theorem 11.2(a) the solver's circuit is chosen after Eve.

The machine of `EveryCode` takes time poly(p, log N) for each of its N calls, so the bound poly(p)/η² is exact only for the circuit. `OneHardCode` is proved with the protocol of `EveryCode`, but its statement asks only for a uniform protocol with error 2^-n and does not repeat the bounds on messages and bits. The quantum remark is proved with the bound of Corollary 6.2(a), for one standard finite set of gates and for classical or quantum advice. In Corollary 6.2(b) the bound on the error, like the security, is only for large n. Some conventions differ by polynomial factors, which the statements absorb: a copy is given by any rows that span it, Eve has to parse the transcript, a quantum Eve pays for her input qubits, and `WeaklyHard` allows one circuit for each prime.

Four statements say a little more than the paper. The exponent 41 counts bits and not codes. Theorem 11.2 allows an action and a transporter of quasi-polynomial size. In Corollary 11.4 the hard codes may have any dimension, not just n/2. Theorem 12.1 holds with 0.99c replaced by any positive constant below c.

To check these proofs, run `python3 check.py key-agreement-from-any-code` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
