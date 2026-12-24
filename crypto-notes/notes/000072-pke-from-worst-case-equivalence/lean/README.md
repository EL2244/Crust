# Public-key encryption from worst-case code equivalence, in Lean

All of Theorem 1.1 is proved, with the scheme, threshold *n*<sup>34*n*</sup> and range of *s* used in the paper. Costs are measured in gates of Boolean or quantum circuits, or in steps of a Turing machine. The project uses Lean 4.34.1 and Mathlib.

**One published theorem is assumed:** Babai's, that string isomorphism can be decided in quasi-polynomial time. The statements that need it take it as the hypothesis `Babai`. Only the decision problem is assumed, and finding the coset is reduced to it. The other algorithms that the paper cites are proved or avoided.

## What to read

To trust the result, read [Definitions](WorstCaseEquivalence/Definitions.lean) and [Statements](WorstCaseEquivalence/Statements.lean), and for the quantum version [QuantumDefinitions](WorstCaseEquivalence/QuantumDefinitions.lean). Together they have under 400 lines. Apart from Mathlib, they import under 2,000 lines of the shared library, for its definitions of codes, probability, circuits, machines, encryption and quantum circuits.

| In the paper | Statement | Proof |
|-|-|-|
| Construction 6.1 is correct, and fair coins run it in polynomial time to within 2<sup>−*n*³</sup> | `SchemeIsCorrect`, `SchemeIsEfficient` | `scheme_is_correct`, `scheme_is_efficient` |
| Whoever breaks it solves every instance in quasi-polynomial time | `Headline` | `headline` |
| Theorem 1.1 | `MainTheorem` | `main_theorem` |
| Theorem 1.1 for quantum circuits | `QuantumTheorem` | `quantum_theorem` |
| The abstract's two cases | `HugeCharacteristic`, `PolynomialCharacteristic` | `huge_characteristic`, `polynomial_characteristic` |
| Proposition 10.1 | `SolverCircuit` | `solver_circuit` |
| Theorem 5.1, counted in gates, up to a factor quasi-polynomial in *n* and polynomial in log \|*K*\| | `SolverSize` | `solver_size` |
| Theorem 5.1 for machines, in the weaker form described below | `SolverMachine` | `solver_machine` |

[Sanity](WorstCaseEquivalence/Sanity.lean) and [QuantumSanity](WorstCaseEquivalence/QuantumSanity.lean) test the definitions. Every finite field and every code can be given, at a length polynomial in *n* and log |*K*|, and the range of the theorem is not empty. For classical and for quantum circuits, hardness holds against tiny circuits and fails against huge ones, and a huge circuit breaks the scheme. A Boolean circuit, a quantum circuit or a polynomial-time machine that tells two messages apart is an attacker of about the same cost, and the scheme without its errors is broken in polynomial time.

## The proof

Start with [Main](WorstCaseEquivalence/Main.lean), then [Solver/Round](WorstCaseEquivalence/Solver/Round.lean), which puts a round together from five steps, and [Sensitivity/NotInvariant](WorstCaseEquivalence/Sensitivity/NotInvariant.lean), which has the central idea.

The formalization follows the paper's plan, but substitutes counterparts for most lemmas of Sections 7 to 9. Lean therefore confirms Theorem 1.1 and Proposition 10.1 without checking the proofs given in those sections.

| Step | In Lean | How it differs |
|-|-|-|
| Lemma 6.3, lossy keys | `Behavior.test_uniform`, `Behavior.test_lossy` | |
| Lemmas 7.1 and 7.3, a component of the group ring | `IsComponent.trace_proportional`, `.tight_frame`, `.meetsEveryPiece` | No complex characters: the center of a component is a field. |
| Proposition 7.4, a direction along the stripes | `exists_directions` | Pigeonhole in the dual lattice, in place of a determinant. |
| Lemma 7.5, computing the lattices | `exists_component`, `exists_coordinates`, `exists_period_generators` | Random elements span the group ring. No factoring of polynomials, and no Hermite normal form. |
| Lemma 8.1, striped keys are lossy | `Stripes.Suit.isLossy` | The noise is a sum of uniform steps on a fine grid, not a Gaussian. |
| Lemma 8.3, the sensitivity is a feature | `Stripes.sensitivity_smul` | The sensitivity integrates a gradient along a path, in place of a Hessian over levels of noise. |
| Lemma 8.4, only short vectors matter | `Grid.ShortPeriods.slope_le` | No Fourier series: a blurred function is flat along a tiny period. |
| Proposition 8.5, it is not invariant | `sensitivity_not_invariant` | Another polynomial in the bound. |
| Lemma 8.6 and Section 9.3, measuring it | `exists_measurement` | Bounded integer samples, and strings on *n*² positions. |
| Lemma 9.2, reducing to a subspace | `exists_split` | The radical of an algebra over the prime field, in place of Rónyai's algorithm and a field extension. |
| Section 9.2, the search | `exists_small_pair`, `search_eq` | The cases are split by the number of equations, not by the dimension. |
| String isomorphism | `Babai.matches_features` | The coset is found from yes-or-no answers. |
| Sections 9.4 and 10, rounds and circuits | `solveBy_correct`, `exists_solver_circuit` | There are *n*² rounds, and each runs all the cases. |

## What is not formalized

- Theorem 5.1 is stated with both oracles filled in, so calls are not counted separately, and the machine and its polynomial depend on the attacker. Its time is shown to be polynomial in *B*(*n*, *q*), where the paper has linear. So if *q* is only a fixed power of *n*, where *B*(*n*, *q*) is exponential, this bound need not beat exponential search. The linear count, which Theorem 1.1 needs, is proved for circuits (`SolverSize`).
- Of Remark 10.2, Theorem 1.1 for quantum circuits is proved. The uniform solver with time 2<sup>*s*</sup>, and uniform quantum attackers, are not. A set of quantum gates must contain NOT, CNOT, Toffoli and Hadamard.
- Section 3, on whether the problem is hard, and the numbers behind it at the end of Section 10. Hardness is a hypothesis of the statements. It is not known to hold anywhere in the range, and the algorithm of Bennett et al. refutes it for *s* above about *n*/2.

To check these proofs, run `python3 check.py pke-from-worst-case-equivalence` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
