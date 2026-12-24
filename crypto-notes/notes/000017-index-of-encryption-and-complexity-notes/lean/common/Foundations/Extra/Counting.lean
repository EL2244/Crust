import Mathlib

/-! Counting the elements of `Fin n` that have a property is the same as filtering the list of all of them. -/

open Finset

theorem Fin.card_filter_eq_length_filter (n : ℕ) (p : Fin n → Prop) [DecidablePred p] (q : Fin n → Bool)
    (h : ∀ i, q i = true ↔ p i) : #(univ.filter p) = ((List.finRange n).filter q).length := by
  obtain rfl : q = fun i => decide (p i) := funext fun i => Bool.eq_iff_iff.2 (by simpa using h i)
  rfl
