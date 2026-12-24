import OneWayActions.Tables.Basic

/-! # Fresh entries avoid given strings, and stay fresh when others are overwritten -/

noncomputable section
namespace OneWayActions
open Classical

variable {I : Type} [Entries I]

theorem pr_randomString_mem_le (n : ℕ) (Y : Finset (List Bool)) : (randomString n).pr (· ∈ Y) ≤ Y.card / 2 ^ n := by
  rw [Law.pr_mem, ← mul_one_div, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [mass_randomString]
  split_ifs
  · rfl
  · positivity

/-- A few given strings are unlikely to include a fresh encoding. -/
theorem pr_exists_encoding_mem_le {U V : Finset I} (sub : U ⊆ V) (F₀ : Table I) (Y : Finset (List Bool)) :
    ((redraw V F₀).pr fun F => ∃ i ∈ U, IsEncoding i ∧ F i ∈ Y) ≤ Y.card * density U :=
  calc _ = (redraw V F₀).pr fun F => ∃ i ∈ U.filter IsEncoding, F i ∈ Y := by simp only [Finset.mem_filter, and_assoc]
    _ ≤ ∑ i ∈ U.filter IsEncoding, (redraw V F₀).pr fun F => F i ∈ Y := Law.pr_exists_mem_le _ _ _
    _ ≤ Y.card * density U := by
      rw [density, Finset.mul_sum]
      refine Finset.sum_le_sum fun i mem => ?_
      rw [pr_redraw_apply (sub (Finset.mem_filter.1 mem).1) (· ∈ Y), mul_one_div]
      exact pr_randomString_mem_le _ Y

/-- Let `f` keep the entries `U` of a table, and compute the others without looking at `V ⊇ U`. Then `U` stays fresh. -/
theorem redraw_map_eq {U V : Finset I} (sub : U ⊆ V) (F₀ : Table I) {f : Table I → Table I}
    (keep : ∀ G, ∀ i ∈ U, f G i = G i) (fixed : ∀ G, (∀ i ∉ V, G i = F₀ i) → ∀ i ∉ U, f G i = f F₀ i) :
    (redraw V F₀).map f = redraw U (f F₀) := by
  rw [← Finset.union_eq_left.2 sub, ← redraw_bind_redraw, Law.bind_map]
  refine (Law.bind_congr_support _ fun G mem => ?_).trans (Law.bind_const _ _)
  rw [redraw, redraw, Law.map_map]
  refine Law.map_congr _ fun x => funext fun i => ?_
  by_cases hi : i ∈ U
  · simp only [keep _ i hi, Function.updateFinset, dite_eq_left hi]
  · rw [Function.updateFinset, dite_eq_right hi]
    exact fixed _ (fun j hj => (dite_eq_right fun h => hj (sub h)).trans ((mem_support_redraw.1 mem).2 j hj)) i hi

end OneWayActions
