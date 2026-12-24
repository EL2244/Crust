import Mathlib
import Shared.Algebra.Codes.Defs
import Shared.Complexity.Definitions.PolyTime

/-!
# The problems

String isomorphism, the way in which groups, cosets, graphs and codes are written down, and the class of groups that
arises from graphs of bounded degree. Permutations are composed from right to left, so the right cosets of the paper are
left cosets here.
-/

noncomputable section

namespace GraphIsomorphism

open Complexity Equiv

variable {n : ℕ}

/-- A group of permutations is given by a list of generators. -/
def generated (generators : List (Perm (Fin n))) : Subgroup (Perm (Fin n)) :=
  Subgroup.closure {g | g ∈ generators}

/-- A coset is described by one of its elements and generators of the group. The empty set is described by `none`. -/
abbrev Description (n : ℕ) : Type := Option (Perm (Fin n) × List (Perm (Fin n)))

open Pointwise in
/-- The set that a description stands for. -/
def described : Description n → Set (Perm (Fin n))
  | none => ∅
  | some (g, generators) => g • (generated generators : Set (Perm (Fin n)))

/-- An input of the string isomorphism problem: a group of permutations of `n` points, and two strings on these points.
A letter is any string of bits. -/
structure StringInput where
  n : ℕ
  generators : List (Perm (Fin n))
  (x y : Fin n → List Bool)

/-- The set `Iso_G(x, y)` of the elements of the group that take `x` to `y`. -/
def StringInput.isomorphisms (I : StringInput) : Set (Perm (Fin I.n)) :=
  {g | g ∈ generated I.generators ∧ ∀ p, I.y (g p) = I.x p}

/-- An input is written as the tuple of its fields, with permutations and strings written as tables. -/
instance : Coded StringInput :=
  .comap (β := Σ n, List (Perm (Fin n)) × (Fin n → List Bool) × (Fin n → List Bool))
    (fun I => ⟨I.n, I.generators, I.x, I.y⟩) (by rintro ⟨⟩ ⟨⟩ ⟨⟩; rfl)

open Classical in
/-- A graph is written as its adjacency matrix. -/
scoped instance : Coded (SimpleGraph (Fin n)) :=
  .comap (fun X v w => decide (X.Adj v w)) fun _ _ h => by
    ext v w
    exact decide_eq_decide.1 (congrFun (congrFun h v) w)

/-- Two graphs on the same `n` vertices. -/
abbrev GraphPair : Type := Σ n : ℕ, SimpleGraph (Fin n) × SimpleGraph (Fin n)

/-- Luks's class `Γ_d`. There is a chain of subgroups from `G` down to the trivial group, in which each is the kernel of
a homomorphism from the one before to `S_d`. A finite group has such a chain if and only if its composition factors are
isomorphic to subgroups of `S_d`, which is the usual definition (`inGamma_iff_compositionFactors`). -/
def InGamma (d : ℕ) (G : Type) [Group G] : Prop :=
  ∃ (l : ℕ) (H : ℕ → Subgroup G), H 0 = ⊤ ∧ H l = ⊥ ∧
    ∀ i < l, ∃ f : H i →* Perm (Fin d), H (i + 1) = f.ker.map (H i).subtype

/-- Generator matrices of two linear codes of length `n`. The rows need not be independent. -/
abbrev CodePair (F : Type) : Type := Σ n k : ℕ, Matrix (Fin k) (Fin n) F × Matrix (Fin k) (Fin n) F

/-- The hull of the code, which is its intersection with its dual, is zero. -/
def HasTrivialHull {F : Type} [Field F] (C : LinearCode F (Fin n)) : Prop := C ⊓ C.dual = ⊥

end GraphIsomorphism
