import Shared.Complexity.PolyTime.Calculus.Coded

/-! # From estimates to colors

The solver can only estimate how often Eve succeeds, but equal rates must get exactly the same color. So it cuts the
estimates only where there is a gap between them. -/

noncomputable section
namespace AnyHardCode.LargeField
open Complexity Finset

variable {T : Type} [Fintype T] {c : T → ℕ} {D : ℕ} {u v : T}

/-- No value of `c` lies within `D` above `c w`. -/
abbrev IsCut (c : T → ℕ) (D : ℕ) (w : T) : Prop := ∀ z, c z ≤ c w ∨ c w + D < c z

/-- The cuts that lie above `c u`. -/
def cutsAbove (c : T → ℕ) (D : ℕ) (u : T) : Finset T := univ.filter fun w => IsCut c D w ∧ c u ≤ c w

/-- Close values are never separated. -/
theorem cutsAbove_eq (h : c u ≤ c v + D) (h' : c v ≤ c u + D) : cutsAbove c D u = cutsAbove c D v :=
  filter_congr fun w _ => and_congr_right fun cut => by have := cut u; have := cut v; omega

/-- Distant values always are, since there are too few values to fill the interval between them. -/
theorem le_of_cutsAbove_eq (h : cutsAbove c D u = cutsAbove c D v) : c v ≤ c u + Fintype.card T * D := by
  have climb (k w) (above : c u ≤ c w) (few : #{z | c w < c z} ≤ k) : c v ≤ c w + k * D := by
    induction k generalizing w with
    | zero => simp_all
    | succ k ih =>
      by_cases cut : IsCut c D w
      · have mem : w ∈ cutsAbove c D v := h ▸ mem_filter.2 ⟨mem_univ w, cut, above⟩
        exact le_add_right (mem_filter.1 mem).2.2
      · obtain ⟨z, higher, near⟩ : ∃ z, c w < c z ∧ c z ≤ c w + D := by simpa using cut
        have fewer : #{y | c z < c y} < #{y | c w < c y} :=
          card_lt_card ((ssubset_iff_of_subset (by gcongr)).2 ⟨z, by simpa⟩)
        linarith [ih z (by omega) (by omega)]
  exact climb _ u le_rfl (card_le_univ _)

variable [Coded T] {C : Type}

open Classical in
/-- A coloring with its colors renamed to small numbers. -/
def renumber (color : T → C) (u : T) : Fin (Fintype.card T) :=
  ⟨((allOf T).map color).idxOf (color u),
    (List.idxOf_lt_length_of_mem (List.mem_map_of_mem (mem_allOf u))).trans_eq (by simp [Nat.card_eq_fintype_card])⟩

@[simp] theorem renumber_eq_iff {color : T → C} : renumber color u = renumber color v ↔ color u = color v := by
  classical exact Fin.ext_iff.trans (List.idxOf_inj (List.mem_map_of_mem (mem_allOf u)))

end AnyHardCode.LargeField
