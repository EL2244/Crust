# The Lean proof

These files prove that every shallow function is a short sum of products, together with both steps of the proof and the
facts of the introduction that put it in perspective. They are written for Lean 4.34.1 and Mathlib. They assume nothing,
and use no axioms beyond `propext`, `Classical.choice` and `Quot.sound`.

## What to read

[Definitions.lean](SumsOfProducts/Definitions.lean) and [Statements.lean](SumsOfProducts/Statements.lean) are about two pages each. Theorem 1.3 needs only Mathlib and the first half of the definitions. Four other statements use circuits, De Morgan
formulas and the class NC¹ (`Shared/Complexity/Definitions`) and the degree of a function
(`Shared/Algebra/MvPolynomial/Defs`).

| In the paper | Statement | Proved in |
|-|-|-|
| **Theorem 1.3** | `ShallowFunctionsAreShortSums` | `Main` |
| The same for circuits, for De Morgan formulas of polynomial size, and for the class NC¹ | `ShallowCircuitsAreShortSums`, `SmallFormulasAreShortSums`, `NC1HasShortSums` | `Main` |
| The same for layered functions (Section 5) | `LayeredFunctionsAreShortSums`, `ShallowFunctionsAreLayered` | `Main` |
| One digest for a layer of gates (Section 2) | `OneDigestForManyGates` | `Digest/Game` |
| The first step, as a protocol (Section 1) | `SmallViewsSuffice` | `Main` |
| **Theorem 6.3**, the first step, with the branching programs | `NormalForm` | `NormalForm` |
| **Proposition 6.4**, the second step | `FromViewsToBlocks` | `Blocks` |
| The bound for all functions, and **Proposition 1.2** | `EveryFunctionIsASum`, `RandomFunctionsAreLongSums`, `FewFunctionsAreShorterSums` | `Remarks/MostFunctions` |
| Equality and the inner product on two blocks | `TwoBlocksAreTooFew`, `CancellationHelps` | `Remarks/TwoBlocks` |
| A protocol gives disjoint products | `ProtocolsGiveSums` | `Remarks/Foreheads` |

`Remarks/Sanity` tests the definitions. For example, it shows that the theorem and its first step are false without the
bound on the depth, that a formula is a circuit of the same depth (the converse is in `NC1`), that one digest cannot serve arbitrarily many gates,
that the bound on the branching programs in Theorem 6.3 excludes some functions, and that the premises of Proposition 6.4 can
hold where its bound beats dealing out the factors among the players.

## The proof

It follows Part II of the paper. Start at [Main.lean](SumsOfProducts/Main.lean), which joins the two steps. The lemmas
of a section are in the folder of the same name, and the comments give the paper's numbers.

| Section | File | Result |
|-|-|-|
| 7. A referee and a team | `Referee` | Lemma 7.8, `exists_division` |
| 8. One digest for many gates | `Digest` | Lemma 8.1, `exists_digest` |
| 9. Splitting among helpers | `Splitting` | Proposition 9.7, `split_lists` and `split_bits` |
| 10. Gathering at collectors | `Gathering` | Lemma 10.3, `gather_digit` |
| 11. The views | `Views` | Proposition 11.8, `exists_transferSystem` |
| 12. Induction over the layers | `Layers`, `NormalForm` | Theorem 6.3, `exists_conversation` and `normal_form` |
| 13. Lowering degrees | `Degrees/Lowering`, `Degrees/Interpolation` | Lemmas 13.4 and 13.6, `lower_degrees` and `merge_vectors` |
| 14. From views to blocks | `Blocks` | Proposition 6.4, `from_views_to_blocks` |

The language of the first step is in `Knowledge`, `Circuits`, `Messages` and `SharedSpaces`.

## Where it differs from the paper

The statements above are the paper's. Some lemmas of Part II are proved only in the form in which they are used, and many
constants inside the proofs differ. A file that takes another route says so at the top. The main differences are these.

- One constant bounds the number of layers, the degree and the exponent of the size of what a player computes.
- In `gather_digit` the view of π(*i*, *y*) may depend on *i* as well as on *y*.
- Section 7 is formalized for ρ = 0, which is the only case the paper uses. Lemma 7.3 is proved with losses that are arbitrarily small powers of the length, so the sharper bounds that the paper gives for it are not checked.
- In Sections 13 and 14 one chain serves every degree in β, and the degrees in α fall together, one step at a time. So
  `lower_degrees` treats two degrees, a high and a low one, and takes Lemma 13.3 (`chain_halves`) as a premise. The
  exponents differ, so *C* = 11 is not checked, and nor are the formulas for *c* and ε in Section 6.

The estimate of the constants by a tower of twos (Section 5) is a remark on the printed proof and is not formalized. Nor
are the earlier results that the introduction cites, none of which is used, or its remarks on pseudorandom functions and
on products in a group. That formulas of polynomial size are shallow is Spira's theorem, which the shared library proves
for De Morgan formulas.

To check these proofs, run `python3 check.py shallow-functions-sums-of-products` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
