import MirrorTheory.Statements
import MirrorTheory.RandomSets.Symmetry
import MirrorTheory.RandomSets.OneByOne
/-!
# The theorem on random sets (Theorem 3.1)

Give a run of the greedy process the value `exp surplus`. On average, step `j` keeps a fraction `b j` of that value. This
holds for the fixed set, for the large sets and for the single points alike. The value starts at `exp (γ / 3 - 4 s m)` or more,
and ends at one.
-/
noncomputable section
open Finset Real
open scoped Pointwise

namespace MirrorTheory
namespace RandomSets
variable {H Ω C : Type} [Fintype Ω] [Fintype C] [DecidableEq C] {R : RandomSets Ω C} {j : ℕ} {U : Finset Ω}

theorem prod_b (R : RandomSets Ω C) : ∏ j : Fin (R.k' + 1), R.b j = ∏ i ∈ Icc 1 R.k', R.b i := by
  rw [Fin.prod_univ_eq_prod_range, prod_range_eq_mul_Ico _ R.k'.add_one_pos, Ico_add_one_right_eq_Icc]
  simp [b]

namespace Hypotheses
variable [Group H] [Fintype H] [MulAction H Ω] [DecidableEq Ω] (h : R.Hypotheses H) (small : R.s ≤ 1 / 8)
include h

omit [Fintype H] in
/-- A single point fits with probability exactly `b j`. -/
theorem pr_single_fits (hj : j ∈ Ioc R.k R.k') (hU : R.Fills j U) : (R.μ j).pr (Disjoint · U) = R.b j := by
  obtain ⟨lo, hi⟩ := mem_Ioc.1 hj
  have single (B) (hB : B ∈ (R.μ j).support) : ∃ y, B = {y} :=
    card_eq_one.1 ((card_eq_sum_counts (h.count_eq j hi B hB)).trans (h.single j hj))
  obtain ⟨c, count⟩ : ∃ c, ∀ c', R.count j c' = if c' = c then 1 else 0 := by
    obtain ⟨B, hB⟩ := (R.μ j).support_nonempty
    obtain ⟨y, rfl⟩ := single B hB
    exact ⟨R.orbit y, fun c => by rw [← h.count_eq j hi _ hB, card_filter, sum_singleton]; simp only [eq_comm]⟩
  calc (R.μ j).pr (Disjoint · U) = (R.μ j).ex fun B => 1 - ∑ x ∈ U, if x ∈ B then 1 else 0 := by
        refine (Law.pr_eq _ _).trans (Law.ex_congr_support _ fun B hB => ?_)
        obtain ⟨y, rfl⟩ := single B hB
        by_cases hy : y ∈ U <;> simp [hy]
    _ = 1 - ∑ x ∈ U with R.orbit x = c, 1 / (R.orbitSize c : ℝ) := by
        rw [Law.ex_sub, Law.ex_const, Law.ex_sum, sum_filter]
        refine congrArg _ (sum_congr rfl fun x _ => ?_)
        rw [← Law.pr_eq, h.pr_mem_eq (h.invariant j (mem_Icc.2 ⟨by omega, hi⟩)) (h.count_eq j hi), count]
        split_ifs with e <;> simp [e]
    _ = R.b j := by simp [b, count, hU c, div_eq_mul_inv]

/-- Translating `F` does not change which positions are free. -/
theorem greedy_free (hU : R.Fills j U) : (h.greedy small).free j U = (R.μ j).pr (Disjoint · U) := by
  obtain _ | j := j
  · simp [Greedy.free, fills_zero.1 hU]
  · rfl

/-- The definition of the surplus, as an identity for one step. -/
theorem surplus_step (hj : j ≤ R.k') (hU : R.Fills j U) :
    R.b j * exp ((h.greedy small).surplus j U) = (R.μ j).pr (Disjoint · U) *
      exp (((R.μ j).cond (Disjoint · U)).ex fun B => (h.greedy small).surplus (j + 1) (U ∪ B)) := by
  obtain large | single := le_or_gt j R.k
  · rw [← h.greedy_b small large, (h.greedy small).surplus_step large hU.card_eq.le, h.greedy_free small hU]
    obtain _ | j := j
    · have : (h.greedy small).μ 0 = (unif H).bind fun g => (R.μ 0).map (g • ·) := rfl
      simp [Greedy.draw, fills_zero.1 hU, this, h.surplus_translate]
    · rfl
  · simp [(h.greedy small).surplus_end single, (h.greedy small).surplus_end (Nat.lt_succ_of_lt single),
      h.pr_single_fits (mem_Ioc.2 ⟨single, hj⟩) hU]

theorem surplus_start : R.γ / 3 - 4 * R.s * R.m ≤ (h.greedy small).surplus 0 ∅ :=
  h.greedy_γ small ▸ (h.greedy small).surplus_start

end Hypotheses
end RandomSets

theorem random_sets_theorem : RandomSetsTheorem := by
  intro H Ω C _ _ _ _ _ _ _ R h small
  calc exp (R.γ / 3 - 4 * R.s * R.m) * ∏ i ∈ Icc 1 R.k', R.b i
      ≤ exp ((h.greedy small).surplus 0 ∅) * ∏ j : Fin (R.k' + 1), R.b j := by
        rw [← R.prod_b]
        exact mul_le_mul_of_nonneg_right (exp_le_exp.2 (h.surplus_start small)) (prod_nonneg fun j _ => h.b_nonneg j.is_le)
    _ ≤ (Law.pi fun j : Fin (R.k' + 1) => R.μ j).pr fun B => (Pairwise fun i j => Disjoint (B i) (B j)) ∧ ∀ _, ¬False :=
        le_pr_success _ (fun _ B => B) (fun _ _ => False) (fun _ _ _ _ => rfl)
          (start := RandomSets.fills_zero.2 rfl) (next := fun j _ hU B hB => hU.union (h.count_eq j j.is_le B hB))
          (Φ := fun j U => exp ((h.greedy small).surplus j U))
          (finish := fun U => by rw [Greedy.surplus_end _ (Nat.lt_succ_of_le h.k_le), exp_zero])
          (c := fun j => R.b j) (nonneg := fun j => h.b_nonneg j.is_le)
          (step := fun j _ U hU => by
            simpa only [not_false_eq_true, and_true] using (h.surplus_step small j.is_le hU).trans_le (pr_mul_exp_le _ _ _))
    _ ≤ _ := Law.pr_mono _ fun _ => And.left

end MirrorTheory
