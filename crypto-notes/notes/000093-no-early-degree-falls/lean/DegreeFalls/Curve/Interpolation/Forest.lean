import DegreeFalls.Curve.Interpolation.Covers
import DegreeFalls.Curve.Maps

/-!
# Ties between generic values form a forest

Two variables of different colours are *tied* if their values come from a common point of the curve, called their
*link*. All that the Horace method needs from the three maps is a set of generic points through which no walk closes up.
Then, among any variables with generic values, one is a leaf: all its ties use the same link.
-/

namespace DegreeFalls.Curve
open Finset Function

variable {K V : Type} [Field K]

/-- Steps from generic points lead to generic points, and no walk through them visits a point twice. -/
structure IsForest (φ : Colour → K → K) (generic : Set K) : Prop where
  ne_zero {u : K} (χ : Colour) : u ∈ generic → φ χ u ≠ 0
  closed {u u' : K} {χ : Colour} : u ∈ generic → φ χ u' = φ χ u → u' ∈ generic
  injective {χ : ℕ → Colour} {u : ℕ → K} : IsWalk φ χ u → u 0 ∈ generic → Injective u

namespace IsForest
variable {φ : Colour → K → K} {generic : Set K}

/-- One cannot walk for ever within a finite set of generic points. -/
theorem eq_empty (h : IsForest φ generic) {L : Set K} (finite : L.Finite) (sub : L ⊆ generic)
    (step : ∀ u ∈ L, ∀ χ, ∃ χ' ≠ χ, ∃ u' ∈ L, u' ≠ u ∧ φ χ' u' = φ χ' u) : L = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun u₀ hu₀ => ?_
  -- A state consists of a point and the colour by which it was reached.
  have (s : L × Colour) : ∃ s' : L × Colour, s'.2 ≠ s.2 ∧ (s'.1 : K) ≠ s.1 ∧ φ s'.2 s'.1 = φ s'.2 s.1 := by
    obtain ⟨χ', turns, u', mem, hu'⟩ := step s.1 s.1.2 s.2
    exact ⟨(⟨u', mem⟩, χ'), turns, hu'⟩
  choose next turns moves same_value using this
  let state (j : ℕ) : L × Colour := Nat.rec (⟨u₀, hu₀⟩, .x) (fun _ => next) j
  have walk : IsWalk φ (fun j => (state (j + 1)).2) fun j => (state j).1 :=
    ⟨fun j => turns (state (j + 1)), fun j => moves (state j), fun j => same_value (state j)⟩
  exact Set.infinite_of_injective_forall_mem (h.injective walk (sub hu₀)) (fun j => (state j).1.2) finite

/-- A generic point is determined by its values in two colours. -/
theorem eq_of_two_colours (h : IsForest φ generic) {χ₁ χ₂ : Colour} (ne : χ₁ ≠ χ₂) {u u' : K} (hu : u ∈ generic)
    (eq₁ : φ χ₁ u' = φ χ₁ u) (eq₂ : φ χ₂ u' = φ χ₂ u) : u' = u := by
  by_contra distinct
  refine (Set.insert_nonempty u {u'}).ne_empty (h.eq_empty ((Set.finite_singleton u').insert u) ?_ fun w hw χ => ?_)
  · rintro _ (rfl | rfl)
    exacts [hu, h.closed hu eq₁]
  obtain ⟨χ', turns, eq⟩ : ∃ χ' ≠ χ, φ χ' u' = φ χ' u := by
    obtain rfl | other := eq_or_ne χ₁ χ
    exacts [⟨χ₂, ne.symm, eq₂⟩, ⟨χ₁, other, eq₁⟩]
  rcases hw with rfl | rfl
  exacts [⟨χ', turns, u', .inr rfl, distinct, eq⟩, ⟨χ', turns, u, .inl rfl, Ne.symm distinct, eq.symm⟩]

end IsForest

/-- The data of the interpolation problem: a map for each colour, a colour for each variable, and the chosen points,
none of which is generic. -/
structure Problem (K V : Type) [Field K] where
  cover : Colour → Cover K
  colour : V → Colour
  points : Finset K
  generic : Set K
  forest : IsForest (fun χ => cover χ) generic
  notMem_generic : ∀ p ∈ points, p ∉ generic
  ne_zero : ∀ p ∈ points, ∀ χ, cover χ p ≠ 0

namespace Problem
variable (𝓟 : Problem K V)

/-- The map that belongs to a variable. -/
def φ (v : V) : Cover K := 𝓟.cover (𝓟.colour v)

/-- The value `a` of the variable `v` comes from a generic point. -/
def IsGeneric (v : V) (a : K) : Prop := ∃ u ∈ 𝓟.generic, 𝓟.φ v u = a

variable {𝓟} {v : V} {a u : K}

theorem IsGeneric.ne_zero (h : 𝓟.IsGeneric v a) : a ≠ 0 := by
  obtain ⟨u, hu, rfl⟩ := h
  exact 𝓟.forest.ne_zero _ hu

theorem IsGeneric.mem (h : 𝓟.IsGeneric v a) (eq : 𝓟.φ v u = a) : u ∈ 𝓟.generic := by
  obtain ⟨u', hu', rfl⟩ := h
  exact 𝓟.forest.closed hu' eq

/-- A variable with a generic value is at none of the chosen points. -/
theorem IsGeneric.notMem_points (h : 𝓟.IsGeneric v a) (eq : 𝓟.φ v u = a) : u ∉ 𝓟.points :=
  fun mem => 𝓟.notMem_generic u mem (h.mem eq)

/-- Among variables with generic values, there is one whose ties all use the same link. -/
theorem exists_leaf {R : Finset V} (nonempty : R.Nonempty) {ξ : V → K} (hξ : ∀ v ∈ R, 𝓟.IsGeneric v (ξ v)) :
    ∃ t ∈ R, ∃ link, 𝓟.φ t link = ξ t ∧
      ∀ v ∈ R, 𝓟.colour t ≠ 𝓟.colour v → ∀ u, 𝓟.φ t u = ξ t → 𝓟.φ v u = ξ v → u = link := by
  classical
  by_contra! another
  -- Otherwise each link can be left through both of its variables, and we can walk among the links for ever.
  let links : Set K := {u | ∃ t ∈ R, ∃ v ∈ R, 𝓟.colour t ≠ 𝓟.colour v ∧ 𝓟.φ t u = ξ t ∧ 𝓟.φ v u = ξ v}
  have leave (t) (ht : t ∈ R) (u) (hu : 𝓟.φ t u = ξ t) : ∃ u' ∈ links, u' ≠ u ∧ 𝓟.φ t u' = 𝓟.φ t u := by
    obtain ⟨v, hv, colours, u', eq_t, eq_v, ne⟩ := another t ht u hu
    exact ⟨u', ⟨t, ht, v, hv, colours, eq_t, eq_v⟩, ne, eq_t.trans hu.symm⟩
  have empty : links = ∅ := by
    refine 𝓟.forest.eq_empty ((R.biUnion fun t => (𝓟.φ t).fibre (ξ t)).finite_toSet.subset ?_) ?_ ?_
    · rintro u ⟨t, ht, _, -, -, eq, -⟩
      exact mem_biUnion.2 ⟨t, ht, ((𝓟.φ t).mem_fibre (hξ t ht).ne_zero).2 eq⟩
    · rintro u ⟨t, ht, _, -, -, eq, -⟩
      exact (hξ t ht).mem eq
    · rintro u ⟨t, ht, v, hv, colours, eq_t, eq_v⟩ χ
      obtain rfl | other := eq_or_ne (𝓟.colour t) χ
      exacts [⟨_, colours.symm, leave v hv u eq_v⟩, ⟨_, other, leave t ht u eq_t⟩]
  obtain ⟨t, ht⟩ := nonempty
  obtain ⟨u, -, hu⟩ := hξ t ht
  obtain ⟨u', mem, -⟩ := leave t ht u hu
  exact Set.notMem_empty u' (empty ▸ mem)

end Problem
end DegreeFalls.Curve
