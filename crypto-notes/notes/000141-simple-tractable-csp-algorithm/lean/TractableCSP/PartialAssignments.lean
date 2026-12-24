import TractableCSP.Definitions

/-! # The variables of a partial assignment -/

namespace TractableCSP
open Finset
variable {D V : Type} [Fintype V] {k : ℕ} {y : Partial V D} {v : V}

/-- The assignments to at most k variables. -/
abbrev Small (k : ℕ) (V D : Type) [Fintype V] := {y : Partial V D // #(vars y) ≤ k}

@[simp] theorem mem_vars : v ∈ vars y ↔ y v ≠ none := by simp [vars, Option.isSome_iff_ne_none]

variable [DecidableEq V]

theorem vars_assign (y : Partial V D) (v : V) (a : D) : vars (assign y v a) = insert v (vars y) := by
  ext u
  by_cases h : u = v <;> simp [assign, h]

theorem card_vars_assign (room : #(vars y) < k) (v : V) (a : D) : #(vars (assign y v a)) ≤ k :=
  vars_assign y v a ▸ (card_insert_le _ _).trans room

end TractableCSP
