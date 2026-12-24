# Slicing the hypercube, in Lean

This project proves the paper's results over the real numbers, with the paper's constants: the slicing theorem, the lower bounds for parity in depth two, and the limit on the method in Section 5. It also proves the constructions that show the bounds to be optimal up to their logarithms. Nothing is assumed, and the only axioms are Lean's three standard ones.

To see what is proved, read [Definitions.lean](HypercubeSlicing/Definitions.lean) and [Statements.lean](HypercubeSlicing/Statements.lean), about 170 lines in all. Besides Mathlib, they use four things from the shared library: flipping a bit (`Cube.flipAt`), circuits (`Complexity.Circuit`), parity (`Complexity.parityOf`) and finite distributions (`Law`). Theorem 1.1 needs only the first, and it is stated a second time with no definitions other than Mathlib's.

The project uses Lean 4.34.1 and Mathlib.

| Paper | Statement | Proved in |
|:-|:-|:-|
| Theorem 1.1(a) | `VertexOnFewSlicedEdges` | `Slicing` |
| Theorem 1.1(b) | `ManyHyperplanesNeeded` | `Slicing` |
| Both parts, for Mathlib's affine subspaces | `VertexOnFewAffinelySlicedEdges`, `ManyAffineHyperplanesNeeded` | `Geometry` |
| Part (a) is optimal up to its logarithm | `EveryVertexOnManySlicedEdges` | `Constructions` |
| The least number of hyperplanes lies between n/(49⌈log n⌉) and ⌈5n/6⌉, so the exponent is 1 | `SlicingNumberBounds`, `ExponentIsOne` | `SlicingNumber` |
| Corollary 4.1 | `EveryBitFeedsManyGates` | `Parity` |
| Parity needs Ω(n/log n) gates and Ω(n²/log n) wires | `ParityNeedsManyGatesAndWires` | `Parity/GatesAndWires` |
| The usual circuit has n + 1 gates and n² + n wires | `UsualParityCircuit` | `Parity/UsualCircuit` |
| The two properties (3.2) suffice, and can be had with expected degree at most m⌈log 64m⌉ | `AdmissibleExponentsFindVertex`, `AdmissibleExponentsExist` | `Slicing` |
| Section 5: they force expected degree Ω(m log m) | `AdmissibleExponentsAreLarge` | `Logarithm` |

## The proof

[Slicing.lean](HypercubeSlicing/Slicing.lean) assembles Theorem 1.1 from the steps of Section 3. Lemmas 3.1 and 3.2, and Section 5, all apply the same pairing lemma, `pr_le_of_partners`. [Examples.lean](HypercubeSlicing/Examples.lean) tests the definitions.

| Paper | Lean | File |
|:-|:-|:-|
| (3.1) and (2.1): influences and changes of sign | `sum_Inf_le`, `ex_signChanges_le` | `Slicing/Influence` |
| The front page's warm-up: if the hyperplanes miss the vertices and slice no edge twice, some vertex has at most 2m sliced edges | `exists_vertex_of_sliced_once` | `Slicing/SlicedOnce` |
| The distribution ν and (3.2) | `mass_tossDown`, `admissible_coinTosses` | `Slicing/Exponents` |
| The distribution p and the set B | `experiment`, `mass_experiment`, `SmallSpread` | `Slicing/Experiment` |
| Lemma 3.1 | `pr_sliced_of_large_spread_le` | `Slicing/HiddenEdges` |
| Lemma 3.2, and its two steps | `pr_smallSpread_le`, `le_Inf_quotient`, `eq_of_same_partner` | `Slicing/SmallSpread` |
| Section 4: an output gate that reads only the first layer | `many_gates_determine_parity` | `Parity` |
| Section 4: every input bit is wired to many gates | `every_bit_is_wired_to_many_gates` | `Parity/GatesAndWires` |
| Section 5: few of the exponents are small, so most are large | `ex_card_small_exponents_le`, `le_sum_pr_large_exponent` | `Logarithm` |

## Where the Lean and the paper differ

- Section 3 is carried out for any distribution with the properties (3.2), and bounds the number of sliced edges by 49 times the expected degree. Here and in Section 5, the degree of P<sub>k</sub> is the sum of its exponents; its degree as a function on the cube can be lower. Part (a) is proved without n ≥ 3 or m ≥ 1.
- Step 1 of Lemma 3.2 completes a square on each edge, where the paper uses the Cauchy–Schwarz inequality.
- Each Ω has an explicit constant. The size of a circuit counts its output gate, and its wires count those from constants; Corollary 4.1 bounds the first layer alone, and `every_bit_is_wired_to_many_gates` the wires from input bits.
- The paper cites Paterson's five hyperplanes without printing them. Lean lists five such hyperplanes and checks every edge.
- The other earlier bounds that the paper cites, among them 4n/5 + O(1), are neither proved nor used. The illustrations are not formalized: the figures, and the stack of O(√n) hyperplanes or gates that deals with most edges or inputs.

To check these proofs, run `python3 check.py hypercube-slicing-lower-bound` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
