# A time-space lower bound of n log(n/S), in Lean

These files prove the paper's theorem with the paper's constants: if S ≥ 1 and n/S ≥ 2<sup>1000</sup>, a randomized branching program with space S and time n·log(n/S)/1000 guesses the first bit of a product of five field elements, written in any basis, with probability at most 1/2 + exp(−(n/S)<sup>1/3</sup>). They also prove that this function is in P in a polynomial basis, and so that some language in P needs time Ω(n·log(n/S)) at every large length, for S up to a small constant times n.

The files use Lean 4.34.1 and Mathlib. **Nothing is assumed** beyond Lean's three standard axioms. Shoup's theorem over F₂, which the paper cites to find the basis, is proved too.

## What to read

[Definitions](BranchingTimeSpace/Definitions.lean) and [Statements](BranchingTimeSpace/Statements.lean) have about a hundred lines each. The field used is `GaloisField 2 N` from Mathlib. Other than Mathlib, they draw on the shared library's finite probability (`Law`). The statements about P use its Turing machines as well, and `HardLanguage` uses its branching programs. The proof of each statement `Foo` is the theorem `foo`.

| In the paper | Statement | Proved in |
|-|-|-|
| Theorem 1.2 | `MainTheorem` | LowerBound |
| The abstract: Ω(n log(n/S)) for space up to cn | `Tradeoff` | LowerBound |
| Space n<sup>0.99</sup> needs time Ω(n log n) | `NLogN` | LowerBound |
| A polynomial basis is found in polynomial time | `FindIrreducible` | Shoup |
| Prod is in P | `ProdInP` | InP |
| A problem in P needs time Ω(n log(n/S)) at error 1/3, for space up to cn | `HardLanguage` | Language, Main |
| Lemma 3.1 | `ProductBias` | Product |
| Lemma 3.2 | `BoxInequality` | Box |
| Proposition 3.3 | `CorrelationBound` | Correlation |
| Section 4: for every function, the bound of Proposition 3.3 says nothing once k ≥ (log N)/320 | `ArgumentEnds` | Limits |
| Section 4: constant space and time O(n⁵) suffice | `ConstantSpaceProgram` | Programs |

## The proof

It is the paper's. The central idea, Steps 3 and 4 of Proposition 3.3, is in [Flips](BranchingTimeSpace/Flips.lean), which speaks of blind spots and mentions no program. Step 1 is in Coloring. Step 2 is in Segments and [Correlation](BranchingTimeSpace/Correlation.lean), which puts the steps together. The final arithmetic is in Parameters. The lower bound uses nothing from the Shoup folder.

Programs and Examples test the definitions. Within the bounds of the theorem a program can compute parity exactly; a program can choose where to read; every function has a program with time and space n; and with more time, programs in either model compute the product in small space. The model without layers can do whatever the layered one can, with log(T + 1) more space. Bases exist at every size, and any other field with a basis of N elements over F₂ gives one of the same functions.

[Machines](BranchingTimeSpace/Machines.lean) proves the remarks of Section 1 on other models. The shared library's word RAM and a local decision tree are branching programs (`ram_program`, `tree_program`), so the lower bound holds for them (`ram_time`, `tree_depth`).

## Where Lean and paper differ

- The input positions are pairs (block, place), and all layers of a program have the same number of nodes, some of which may be unreachable. "Time T and space S" means at most T and at most S, and neither need be an integer.
- `HardLanguage` is proved for the product on plain bit strings (`prodLanguage_hard`). It covers lengths that are not multiples of five, and uses the model without layers, where space is the logarithm of the number of nodes.
- Lemma 3.2 is proved for any number of parties (`pow_ex_le_boxMean`), and does not need F to be bounded.
- The word RAM gets one input bit in each word. Its time is the number of steps it takes, not the number of reads, and its space includes log(T + 1) bits for the position in its stream of random words.

To check these proofs, run `python3 check.py branching-program-time-space` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
