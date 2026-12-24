import GraphIsomorphism.Classification
import Shared.Complexity.Definitions.Oracle

/-!
# The results

`PolyTimeIn T f` says that one deterministic Turing machine computes `f`, within `(length of the input + T + 1) ^ c`
steps for a constant `c`. With `T = n ^ log n` this is time `n ^ O(log n)` on inputs of polynomial length. The machine
and the constant do not depend on the parameter `d`, which is part of the input in Theorem 1.3 and is read off the graph
in Corollary 1.4. Numbers are written in unary. A condition on the input is a promise, which the machine need not check.
-/

namespace GraphIsomorphism

open Complexity Equiv

/-- **Theorem 1.1.** String isomorphism on `n` points can be solved in time `n ^ O(log n)`. -/
def StringIsomorphism : Prop :=
  Schreier → Cameron →
    ∃ solve : ∀ I : StringInput, Description I.n,
      PolyTimeIn (fun I => I.n ^ Nat.log 2 I.n) solve ∧ ∀ I, described (solve I) = I.isomorphisms

/-- **Corollary 1.2.** Isomorphism of graphs with `n` vertices can be decided in time `n ^ O(log n)`. -/
def IsomorphismOfGraphs : Prop :=
  Schreier → Cameron →
    ∃ test : GraphPair → Bool,
      PolyTimeIn (fun I => I.1 ^ Nat.log 2 I.1) test ∧ ∀ n X Y, test ⟨n, X, Y⟩ ↔ Nonempty (X ≃g Y)

/-- **Corollary 1.2, continued.** Generators of the automorphism group of a graph can be computed in the same time. -/
def AutomorphismGroup : Prop :=
  Schreier → Cameron →
    ∃ solve : ∀ I : Σ n : ℕ, SimpleGraph (Fin n), List (Perm (Fin I.1)),
      PolyTimeIn (fun I => I.1 ^ Nat.log 2 I.1) solve ∧
        ∀ n X g, g ∈ generated (solve ⟨n, X⟩) ↔ ∀ v w, X.Adj (g v) (g w) ↔ X.Adj v w

/-- **Corollary 1.2, continued.** So can the intersection of two cosets of permutation groups of degree `n`. -/
def CosetIntersection : Prop :=
  Schreier → Cameron →
    ∃ solve : ∀ I : Σ n : ℕ, Description n × Description n, Description I.1,
      PolyTimeIn (fun I => I.1 ^ Nat.log 2 I.1) solve ∧
        ∀ n C D, described (solve ⟨n, C, D⟩) = described C ∩ described D

/-- A number `d ≥ 2`, and an input of string isomorphism whose group is in `Γ_d`. -/
abbrev RestrictedInput : Type := {I : ℕ × StringInput // 2 ≤ I.1 ∧ InGamma I.1 (generated I.2.generators)}

/-- **Theorem 1.3.** String isomorphism on `n` points for groups in `Γ_d` can be solved in time `n ^ O(log d)`. -/
def RestrictedStringIsomorphism : Prop :=
  Schreier → GroheNeuenSchweitzer →
    ∃ solve : ∀ I : RestrictedInput, Description I.1.2.n,
      PolyTimeIn (fun ⟨(d, I), _⟩ => I.n ^ Nat.log 2 d) solve ∧
        ∀ d I h, described (solve ⟨(d, I), h⟩) = I.isomorphisms

open Classical in
/-- **Corollary 1.4.** Isomorphism of graphs with `n` vertices and maximum degree at most `d ≥ 2` can be decided in time
`n ^ O(log d)`. The machine works on all pairs of graphs, and only the degree of the first one counts. -/
def BoundedDegree : Prop :=
  Schreier → GroheNeuenSchweitzer →
    ∃ test : GraphPair → Bool,
      PolyTimeIn (fun I => I.1 ^ Nat.log 2 (max 2 I.2.1.maxDegree)) test ∧
        ∀ n X Y, test ⟨n, X, Y⟩ ↔ Nonempty (X ≃g Y)

/-- **The remark after Corollary 1.4.** A problem that can be decided in polynomial time with an oracle for graph
isomorphism can be decided without one in time `n ^ O(log n)`, on inputs of `n` bits. -/
def ReducibleProblems : Prop :=
  Schreier → Cameron → ∀ (α : Type) [Coded α] (A : Set α), CookReduces A {I : GraphPair | Nonempty (I.2.1 ≃g I.2.2)} →
    ∃ test : α → Bool, PolyTimeIn (fun a => codeLength a ^ Nat.log 2 (codeLength a)) test ∧ ∀ a, test a ↔ a ∈ A

open LinearCode in
/-- **The same remark, continued.** Over a fixed finite field, however its elements are written, permutation
equivalence of linear codes of length `n` with trivial hull can be decided in time `n ^ O(log n)`. -/
def CodeEquivalence : Prop :=
  Schreier → Cameron → ∀ (F : Type) [Field F] [Finite F] [Coded F],
    ∃ test : CodePair F → Bool,
      PolyTimeIn (fun I => I.1 ^ Nat.log 2 I.1) test ∧
        ∀ n k G H, HasTrivialHull (ofGenerator G) → HasTrivialHull (ofGenerator H) →
          (test ⟨n, k, G, H⟩ ↔ (ofGenerator G).PermEquivalent (ofGenerator H))

end GraphIsomorphism
