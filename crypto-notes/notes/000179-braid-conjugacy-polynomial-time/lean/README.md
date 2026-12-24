# Braid conjugacy in polynomial time, in Lean

One Turing machine decides whether two braids are conjugate, and writes out a conjugator, in time polynomial in both
their length and the number of strands. This is proved here, together with the paper's results on tuples of
words in the Artin generators.
**Nothing is assumed**: there are no hypotheses, and no axioms beyond Lean's standard three.

## What to read

The project uses Lean 4.34.1 and Mathlib.
[Definitions](BraidConjugacy/Definitions.lean) and [Statements](BraidConjugacy/Statements.lean) take four pages. From
our shared library they use Artin's presentation of the braid group (`Algebra/Groups/PresentationDefs`) and Turing
machines, codes and polynomial time (`TuringMachine`, `Encoding` and `PolyTime` in `Complexity/Definitions`).
[Main](BraidConjugacy/Main.lean) puts the proofs together, and [Examples](BraidConjugacy/Examples.lean) tests the
definitions.

| Paper | Theorem in Lean |
|-|-|
| Theorem 1.1 | `conjugacy_in_polynomial_time` |
| Conjugate braids have short conjugators | `short_conjugators` |
| Theorem 6.1, for input in the Artin generators | `simultaneous_conjugacy_in_polynomial_time` |
| Proposition 6.2 | `pairs_with_only_long_conjugators`, `compression_is_necessary` |
| Theorem 6.3(a) | `time_polynomial_in_shortest_conjugator` |
| Theorem 6.3(b) and Landau's bound | `time_polynomial_in_largest_order`, `landau_bound` |
| Together they match Proposition 6.2 | `no_longer_conjugators` |

The number of strands and all indices are written in unary, so that *k* pairs of words of length *ℓ* take O(*nkℓ*) bits
(`TuplePair.codeLength_le`). The algorithms for Theorem 6.3 also reject tuples that are not conjugate.

## The proof

The proof uses the same main idea as the paper: many iterates of a loop force a wide crossing, and a simple one lies on the axis.
The means are different. The paper rests on hyperbolic geometry, Nielsen–Thurston theory and, for periodic braids,
convex optimization. Here a braid acts on the free group of loops around the pegs, and topology enters only through the
circular order in which loops leave the base point. Because a word in the Artin generators shifts its axis by only polynomially many places, we list the closest returns one by one. The paper also allows compressed maps of surfaces with handles, and uses towers instead.

| Folder | Its part | In the paper |
|-|-|-|
| Braids, Loops | Braids act faithfully on loops and preserve their order | Sections 8, 18.1 |
| Counting | An exponentially long loop is known by how often it takes each short route | Sections 2, 9 |
| Algorithms | Making a loop round. One curve and its image determine a conjugator | Section 14, Appendices A, B |
| Circle | Closest returns, wide crossings, the axis and the next basin | Sections 10–12, 13.1 |
| Leaf | Lining up two attracting leaves, and bounding the power that is left over | Sections 13, 17 |
| Rotation | Undoing the disguise of a rotation | Appendix C |
| Outer | The tubes, and the three cases outside them | Section 16, Lemma 18.4 |
| Tubes | The recursion on the contents of the tubes | Sections 18.3–18.5 |
| LowerBound, Length | Long conjugators, and Landau's bound | Section 20 |

A good place to start is [Outer/Spec](BraidConjugacy/Outer/Spec.lean), where the two halves of the algorithm meet. Then
[Outer/Algorithm](BraidConjugacy/Outer/Algorithm.lean) shows the three cases, [Circle/Wide](BraidConjugacy/Circle/Wide.lean)
and [Circle/Axis](BraidConjugacy/Circle/Axis.lean) the main idea, and [Tubes/Solve](BraidConjugacy/Tubes/Solve.lean) the
recursion.

The main idea is checked in the terms of these files, for loops in place of arcs:

| Paper | Step in Lean |
|-|-|
| An arc system has at most *m* arcs | `card_le_of_apart`: at most *D* = 8*n* + 5 disjoint oriented loops |
| Lemma 11.2 | `Surface.exists_wide`: (*D* + 1)(2*D* + 3) wedges force a wide crossing |
| Lemma 12.1(b) | `onAxis_of_wide`: a closest return that lasts three rounds is fixed, or lasts for ever |
| Fact 8.6(b) | `exists_steady_power`: a power of exponent O(*n*²), corrected by full twists, takes no loop around the boundary |
| Proposition 12.2 | `exists_onAxis_of_braid`: 3(8*n* + 6)(16*n* + 13) iterations reveal the axis or a fixed loop, which may be the boundary. `Stretches.exists_onAxis`: for such a power that fixes no other simple loop, one more iteration reveals the axis |

## What is not covered

- The Lean checks the paper's theorems, and not its proofs. Even the lemmas that have counterparts here are stated
  differently: a crossing has to last three rounds here and two in the paper, a round repeats the braid O(*n*²) times
  here and O(*n*) times in the paper, the constants in the number of rounds differ from (11.3), and the towers are
  argued on paper only. As in the paper, the exponent of the running time is not computed.
- The original Theorem 6.1 also takes as input *extended* words, which contain full twists with exponents in binary. Because our algorithm follows a spiral one turn at a time, its input has to be in the Artin generators. For the same reason,
  Corollary 18.7 is proved only in the form of Theorem 6.3(a), which measures conjugators by their length.
- Theorem 8.10, the paper's tool for all punctured surfaces, is not formalized here, as we work in the disc. Its parts
  (a) and (c) are proved in the [Lean of note 000180](../../000180-mapping-class-conjugacy-gi-equivalent/lean/README.md).

To check these proofs, run `python3 check.py braid-conjugacy-polynomial-time` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
