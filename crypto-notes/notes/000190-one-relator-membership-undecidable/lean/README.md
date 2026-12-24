# The theorems in Lean

This project proves Theorems 1.1, 1.2 and 5.1 and Corollary 1.3 of the paper, in full and with no hypotheses. It uses Lean 4.34.1 and Mathlib, and "decidable" is Mathlib's `ComputablePred`. The only axioms are `propext`, `Classical.choice` and `Quot.sound`.

To trust it, read [Statements.lean](SubgroupMembership/Statements.lean) and [Definitions.lean](SubgroupMembership/Definitions.lean), about four pages together. Beyond Mathlib they use only half a page of the shared library, `Shared.Algebra.Groups.PresentationDefs`, which defines the value of a word and Artin's presentation of the braid groups. [Main.lean](SubgroupMembership/Main.lean) puts the proofs together.

| Paper | What it says | Lean |
|-|-|-|
| Theorem 1.1 | *E* has a finitely generated subgroup with undecidable membership, and *E* ≅ *F*₃ ⋊ ℤ. | `one_relator_undecidable`, `free_by_cyclic` |
| Theorem 1.2(a) | *A*(*Cₙ*) has such a subgroup for *n* ≥ 5. | `cycles_undecidable` |
| Theorem 1.2(b) | So do *B*₄ and Aut(*F*₂). | `braids_undecidable` |
| Corollary 1.3 | Subgroup membership is decidable in *A*(Γ) exactly for chordal Γ, and in *Bₙ* exactly for *n* ≤ 3. | `artin_classification`, `braid_classification` |
| Theorem 5.1 | *G* has an undecidable double coset *K*⟨*t*⟩. | `double_coset_undecidable` |
| Sections 2.4, 5.3 | The subgroup can be chosen so that the word tested at 2<sup>*n*</sup> lies in it exactly when the *n*th program halts. | `halting_as_membership` |
| Section 2.5 | The six generators run the Collatz map. | `collatz_as_membership` |
| Section 3 | *E* does not contain *F*₂ × *F*₂. | `no_product_of_free_groups` |
| Section 3 | The automorphism of *F*₃ grows quadratically. | `quadratic_growth` |
| Section 3 | The orbit of a finite set under one automorphism can generate an undecidable subgroup of *F*₃. | `orbit_undecidable` |
| Section 3 | No computable function bounds the distortion of an undecidable subgroup of *E*. | `distortion_not_computable` |
| Section 6.3 | The *k*-th powers of the five twists generate *A*(*C*₅), for every *k* ≥ 3. | `pentagon_in_braids` |
| Theorem 4.2 | Minsky's theorem, from the shared library. | `Complexity.IsEnumerable.exists_counterMachine`, `Complexity.exists_undecidable_counterMachine` |
| Proposition 5.3, Lemma 5.4 | The network, in the variant described below. | `Network.exists_lists`, `Gadget.exists_eval_partrec` |
| (5.3), Section 5.3 | Which of the tested words lie in *K*⟨*t*⟩ and in *H*. | `OneRelator.mem_doubleCoset_iff`, `OneRelator.ladder_mem_iff`, `OneRelator.exists_subgroup` |
| Remark 5.5 | *G* ≅ *F*₂ ⋊ ℤ. | `BKS.freeByCyclic` |
| Proposition 6.1 | The explicit words for every cycle. | `Cycle.test_mem_iff` |

The last five rows are lemmas. They are stated beside their proofs, and most use definitions beyond the two files above.

Two more theorems test the definitions: `generators_do_not_matter` and `decidable_excludes_undecidable`. By `isChordal_iff`, a graph is chordal exactly when every cycle of length at least four has a chord in Mathlib's sense. By `not_hasUndecidableSubgroup_free` and `E.wordProblem_decidable`, free groups of finite rank have no undecidable finitely generated subgroup, and the trivial subgroup of *E* is decidable. [Sanity.lean](SubgroupMembership/Sanity.lean) has examples on both sides of the definitions.

## The cited theorems are proved too

The paper's constructions are in the folders `OneRelator` and `Cycles`. Everything that its proofs take from the literature is proved as well, in the form needed.

- **Koberda's theorem,** for these five twists and every exponent from 3 on, by ping-pong on subwords in Artin's action on a free group. No surfaces are used (`Braids/Pentagon.lean`).
- **Dyer, Formanek and Grossman:** there is a homomorphism *B*₄ → Aut(*F*₂) whose kernel is the centre (`Braids/Automorphisms.lean`). **Nielsen:** Aut(*F*₂) is finitely generated (`Background/Nielsen.lean`).
- **Kapovich, Weidmann and Myasnikov,** for chordal graphs. The algorithm saturates a drawing clique by clique, and by Dirac's lemma a saturated drawing extends to an action (`Decidable/Chordal.lean`).
- **Mihailova** (`Cycles/Square.lean`). The theorems of Minsky, Conway and Novikov–Boone come from the shared library.

Algorithms and reductions are mostly built for the shared library's Turing machines, which it proves equivalent to Mathlib's recursive functions.

## Where the Lean differs from the paper

- The network follows while programs, not counter machines. Its main line has type (2, 1), so the orbit begins at the base point and does not run backwards for ever. The clause of Lemma 5.4 about undefined values is then unnecessary, and it is left unproved.
- The square root is applied to the cosets of *K*, and works for every subgroup *K* (`OneRelator.ladder_mem_iff`).
- The undecidable map of Section 6.1 extends the shared library's map to the integers.
- `collatz_as_membership` speaks of natural numbers, as the Collatz conjecture does. `Cycle.test_mem_iff` covers all integers.
- That *E* contains no *F*₂ × *F*₂ follows from the absence of ℤ² in *F*₃, by the Nielsen–Schreier theorem, and not from Feighn and Handel.

Results that the paper quotes only for comparison are not formalized. Among them are Magnus's theorem, decidability in *G*, in 3-manifold groups and for linear growth (and with it the claims that the rank 3 and the quadratic growth are least), and the absence of *F*₂ × *F*₂ from *A*(*Cₙ*) and *B*₄. Nor is the sentence about 3-manifolds in Remark 5.5.

To check these proofs, run `python3 check.py one-relator-membership-undecidable` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
