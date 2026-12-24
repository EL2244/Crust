# How many threshold gates parity needs, in Lean

Both theorems of the paper are proved with their constants unchanged, and so are the constructions showing that the first is tight up to logarithms and the second up to its constant. Nothing is assumed. The project uses Lean 4.34.1 and
Mathlib.

## What to read

To trust the results, read `ParityThreshold/Definitions.lean` and `ParityThreshold/Statements.lean`, which take two pages
together. Beyond Mathlib, they use three things from the shared library: circuits
(`Shared/Complexity/Definitions/Circuit.lean`), the one line that defines `parityOf`
(`Shared/Complexity/Definitions/BooleanMeasures.lean`), and, for the remark on 99% of the inputs only, probability under the
uniform distribution (`Shared/Probability/Definitions.lean`).

| In the paper | Statement | Proof |
|-|-|-|
| Theorem 1.1, the lower bound for parity | `ParityLowerBound` | `parity_lower_bound` in `Parity` |
| Theorem 1.2, the common subcube | `CommonSubcube` | `common_subcube` in `Subcube` |
| Abstract: counting is optimal up to logarithms | `CountingIsOptimal` | `counting_is_optimal` in `Parity` |
| Abstract: a subcube of dimension Ω(n/m) | `LargeCommonSubcube` | `large_common_subcube` in `Subcube` |
| The counting circuit, with small integer weights | `CountingCircuit` | `counting_circuit` in `Parity/Counting` |
| On 99% of the inputs, a square root is saved | `MostInputsNeedFewerGates` | `most_inputs_need_fewer_gates` in `Parity/Counting` |
| The dimension drops by O(m<sup>r</sup>) for every r > 1 | `EveryExponentAboveOne` | `every_exponent_above_one` in `Subcube` |
| Some gates allow only dimension n/(m+1) | `SubcubeIsOptimal` | `subcube_is_optimal` in `Subcube/Optimal` |
| Gates may have any real weights | `WeightsAreArbitrary` | `weights_are_arbitrary` in `Threshold` |

The library's threshold gates have unbounded integer weights, and the last row shows that real weights give the same gates.
The lower bounds are for these gates. In the counting circuit the weights of each gate are integers that total O(n) for fixed
depth (`smallWeights`), so `CountingIsOptimal` says that large weights save no more than the logarithms.
Theorem 1.1 measures depth as the paper does, by the longest path from an input bit to the output. The statements about
depth at most d use the library's levels, and `inSizeDepth_iff_paths` shows that the two notions agree. `Examples` checks that
Theorem 1.1 applies to every threshold circuit for the parity of three or more bits, that counting gives circuits of every
exact depth, that 28 gates suffice for 999 bits, that comparing binary numbers needs exponentially large weights, and that
both theorems say something for concrete numbers.

## The proof

A good place to start is `Subcube/EqualWeights`, where Lemmas 3.1 and 3.2 settle the case of weights ±1 in twenty lines.
Section 2.1 sketches this case with a simpler dial and no constant. The Lean proof uses the dial of Lemma 3.2 and needs n ≥ 54mk.

| Step | Lean | File |
|-|-|-|
| Lemma 3.1: few bits turn a polynomial of low degree | `few_bits_turn` | `Subcube/Turning` |
| Lemma 3.2: the dial | `dial_turns` | `Subcube/Dial` |
| Section 2.1: wide margins for weights ±1 | `exists_wide_margins` | `Subcube/EqualWeights` |
| Lemma 3.3: margins at the greatest profit | `narrow_if_on`, `wide_if_off` | `Subcube/Allocation` |
| Lemma 3.4: few bits are sold | `few_sold` | `Subcube/Allocation` |
| Equations (3.2) and (3.3) | `geometric`, `total_degree` | `Subcube/Parameters` |
| The input and the candidates | `exists_candidates` | `Subcube/Candidates` |
| The free bits | `exists_free_bits` | `Subcube/FreeBits` |
| Removing the layers | `product_of_widths` | `Parity/Layers` |

The formal proof departs from the printed one in four small ways.

- Only the thresholds are perturbed. Weights that are zero do no harm.
- The input is chosen before the candidates, and heavy bits are counted instead of ranked.
- The free bits are a uniformly random set of k candidates, instead of one from each of k parts.
- Layers may be empty. So the bound of Theorem 1.1 also holds for depth at most d, provided that there are at least d gates
  (`size_lower_bound`).

## What is left out

The background in the introduction is not formalized: the earlier bounds, the comparisons with them, and the remarks on
slicing the edges of the cube. Nor is the informal account in Section 2, apart from the case of weights ±1. No proof uses
any of these.

To check these proofs, run `python3 check.py parity-threshold-circuit-size` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
