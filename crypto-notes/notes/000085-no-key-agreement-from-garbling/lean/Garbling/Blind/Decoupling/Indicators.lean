import Shared.Probability.Basic

/-!
# Indicators, and sums that are cut off at 1

The count of Appendix A.5 adds up events over many pairs of views and many seats. These are the small rules for such
sums.
-/

noncomputable section
namespace Garbling.Blind.Crowd
open Classical

def indicator (P : Prop) : ℝ := if P then 1 else 0

variable {P Q : Prop}

theorem indicator_pos (h : P) : indicator P = 1 := ite_eq_left h
theorem indicator_neg (h : ¬P) : indicator P = 0 := ite_eq_right h
theorem indicator_nonneg (P : Prop) : 0 ≤ indicator P := ite_nonneg zero_le_one le_rfl
theorem indicator_le_one (P : Prop) : indicator P ≤ 1 := ite_le_one le_rfl zero_le_one
theorem indicator_mono (h : P → Q) : indicator P ≤ indicator Q := by grind [indicator]

/-- The union bound. -/
theorem indicator_exists_le {ι : Type} (s : Finset ι) (E : ι → Prop) :
    indicator (∃ i ∈ s, E i) ≤ ∑ i ∈ s, indicator (E i) := by
  by_cases h : ∃ i ∈ s, E i
  · obtain ⟨i, mem, occurs⟩ := h
    exact (indicator_mono fun _ => occurs).trans
      (Finset.single_le_sum (f := fun i => indicator (E i)) (fun _ _ => indicator_nonneg _) mem)
  · exact (indicator_neg h).trans_le (Finset.sum_nonneg fun _ _ => indicator_nonneg _)

theorem ex_indicator {α : Type} (μ : Law α) (E : α → Prop) : (μ.ex fun a => indicator (E a)) = μ.pr E := rfl

theorem sum_pr_nonneg {α ι : Type} [Fintype ι] (μ : Law α) (E : ι → α → Prop) : 0 ≤ ∑ i, μ.pr (E i) :=
  Finset.sum_nonneg fun _ _ => Law.pr_nonneg _ _

/-- A sum of at most `n` terms, each at most `b`. -/
theorem sum_few_le {ι : Type} {s : Finset ι} {f : ι → ℝ} {n : ℕ} {b : ℝ} (few : s.card ≤ n) (nonneg : 0 ≤ b)
    (h : ∀ i ∈ s, f i ≤ b) : ∑ i ∈ s, f i ≤ n * b := by
  grw [s.sum_le_card_nsmul f b h, nsmul_eq_mul, few]

theorem sum_pairs_le {d : ℕ} {f : Fin d × Fin d → ℝ} {b : ℝ} (h : ∀ c, f c ≤ b) : ∑ c, f c ≤ d ^ 2 * b :=
  (Finset.sum_le_sum fun c _ => h c).trans (by simp [sq])

theorem min_one_le_add {a b c : ℝ} (nonneg : 0 ≤ c) (h : a ≤ b + c) : min 1 a ≤ min 1 b + c :=
  (min_le_min (le_add_of_nonneg_right nonneg) h).trans_eq (min_add_add_right 1 b c)

end Garbling.Blind.Crowd
