import Mathlib

/-!
# Complexes, layer systems and minors

The definitions of Section 2. A sequence of complexes is a list, and `Maximal (· ∈ K) T` says that `T` is a maximal face
of `K`. Unlike Mathlib's simplicial complexes, the paper's have the empty set as a face, and it may be a maximal one.
-/

noncomputable section
namespace PolyhedronDiameter
open Finset

/-- A family of subsets of `V`. -/
abbrev Family (V : Type*) := Finset (Finset V)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A *complex* contains the empty set and is closed under taking subsets. Its members are its *faces*. -/
structure IsComplex (K : Family V) : Prop where
  empty_mem : ∅ ∈ K
  isLowerSet : IsLowerSet (K : Set (Finset V))

/-- The *rank* of `K`, the largest size of a face, is at most `d`. -/
def RankAtMost (K : Family V) (d : ℕ) : Prop := ∀ T ∈ K, #T ≤ d

/-- The *link* of `T` in `K`. -/
def link (K : Family V) (T : Finset V) : Finset (Finset V) := {U | Disjoint U T ∧ U ∪ T ∈ K}

/-- The *support* of `K`. -/
def support (K : Family V) : Finset V := {x | {x} ∈ K}

/-- The *union* of a sequence. The rank and the support of a sequence are those of its union. -/
def unionOf (𝒦 : List (Family V)) : Finset (Finset V) := {T | ∃ K ∈ 𝒦, T ∈ K}

/-- **Definition 2.1.** A sequence of complexes is *convex* if `K ∩ K'' ⊆ K'` whenever `K`, `K'` and `K''` occur in it in
this order, next to each other or not. -/
structure IsConvex (𝒦 : List (Family V)) : Prop where
  isComplex : ∀ K ∈ 𝒦, IsComplex K
  between : ∀ K K' K'', [K, K', K''].Sublist 𝒦 → K ∩ K'' ⊆ K'

/-- A *layer system* is a convex sequence in which no set is a maximal face of the terms in two different places. -/
structure IsLayerSystem (𝒦 : List (Family V)) : Prop where
  convex : IsConvex 𝒦
  maximal_once : 𝒦.Pairwise fun K K' => ∀ T, Maximal (· ∈ K) T → ¬Maximal (· ∈ K') T

/-- The lengths of the layer systems of rank at most `d` on a set of `n` elements. -/
def lengths (d n : ℕ) : Set ℕ :=
  {t | ∃ 𝒦 : List (Family (Fin n)), IsLayerSystem 𝒦 ∧ RankAtMost (unionOf 𝒦) d ∧ 𝒦.length = t}

/-- **F(d, n)** is the largest of these lengths. That there is a largest is the statement `LargestLength`. -/
def F (d n : ℕ) : ℕ := sSup (lengths d n)

/-- **Definition 2.2.** A *minor* `ℳ` of `𝒦` consists of the links of a common face `S` in a nonempty run of consecutive
terms. -/
def IsMinor (ℳ 𝒦 : List (Family V)) : Prop :=
  ∃ run S, List.IsInfix run 𝒦 ∧ run ≠ [] ∧ (∀ K ∈ run, S ∈ K) ∧ ℳ = run.map (link · S)

/-- **Equation (2.1):** the cost of `r` halvings. -/
def M (r d : ℕ) : ℕ := (2 ^ (6 * r + 49) * r ^ 6) ^ (5 * r) * d ^ 5

end PolyhedronDiameter
