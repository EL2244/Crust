import Mathlib

/-! Coherent configurations (Section 5.4). A tuple is a list, and the color of `z` over `u` is `χ (z ++ u)`. -/

noncomputable section

namespace GraphIsomorphism

open Equiv

variable {V C : Type}

/-- `χ` colors the tuples of length at most `w` coherently (Definition 5.7). Its values on longer tuples are ignored. -/
structure IsCoherent (w : ℕ) (χ : List V → C) : Prop where
  /-- The color of a tuple determines its length, -/
  length_eq {u v : List V} : u.length ≤ w → v.length ≤ w → χ u = χ v → u.length = v.length
  /-- which of its entries are equal, -/
  eq_iff {u v : List V} : u.length ≤ w → v.length ≤ w → χ u = χ v →
    ∀ p ∈ u.zip v, ∀ q ∈ u.zip v, p.1 = q.1 ↔ p.2 = q.2
  /-- the color of every tuple that is made of its entries, -/
  rearrange {u v : List V} : u.length ≤ w → v.length ≤ w → χ u = χ v →
    ∀ z : List (V × V), z ⊆ u.zip v → z.length ≤ w → χ (z.map Prod.fst) = χ (z.map Prod.snd)
  /-- and the number of ways to extend it to each color. -/
  ncard_eq {u v : List V} : u.length < w → v.length < w → χ u = χ v →
    ∀ c, {a | χ (a :: u) = c}.ncard = {a | χ (a :: v) = c}.ncard

/-- For each length up to `h`, all tuples of distinct points of `Δ` have the same color (Definition 5.9). -/
def Homogeneous (χ : List V → C) (h : ℕ) (Δ : Finset V) : Prop :=
  ∀ u v : List V, u.Nodup → v.Nodup → (∀ a ∈ u, a ∈ Δ) → (∀ a ∈ v, a ∈ Δ) →
    u.length ≤ h → v.length = u.length → χ u = χ v

/-- What is known about the first configuration of a query (Definition 5.10): all points look alike, but not all
6-tuples do. -/
structure IsQuery [Fintype V] (χ : List V → C) : Prop where
  coherent : IsCoherent 7 χ
  alike : Homogeneous χ 1 Finset.univ
  differ : ¬Homogeneous χ 6 Finset.univ

/-- The permutations that take `χ` to `χ'` on the tuples of length at most `w`. -/
def configIsos (w : ℕ) (χ χ' : List V → C) : Set (Perm V) := {g | ∀ u : List V, u.length ≤ w → χ' (u.map g) = χ u}

end GraphIsomorphism
