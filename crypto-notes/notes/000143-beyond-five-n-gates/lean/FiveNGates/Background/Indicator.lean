import Shared.Probability.Basic

/-! # Indicators, for counting with real sums -/

noncomputable section

namespace FiveNGates

open Finset

open Classical in
/-- The indicator of a statement. -/
def ind (p : Prop) : ℝ := if p then 1 else 0

variable {p q : Prop} {ι : Type*}

theorem ind_eq_ite (p : Prop) [Decidable p] : ind p = if p then 1 else 0 := by
  by_cases h : p <;> simp [ind, h]

theorem ind_of (h : p) : ind p = 1 := ite_eq_left h

theorem ind_of_not (h : ¬p) : ind p = 0 := ite_eq_right h

@[simp] theorem ind_true : ind True = 1 := ind_of trivial

@[simp] theorem ind_false : ind False = 0 := ind_of_not id

theorem ind_congr (h : p ↔ q) : ind p = ind q := by rw [h]

theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by by_cases h : p <;> simp [h]

theorem ind_le_one (p : Prop) : ind p ≤ 1 := by by_cases h : p <;> simp [h]

theorem ind_mono (h : p → q) : ind p ≤ ind q := by
  by_cases hp : p
  · rw [ind_of hp, ind_of (h hp)]
  · exact (ind_of_not hp).trans_le (ind_nonneg q)

theorem ind_le_add {r : Prop} (h : p → q ∨ r) : ind p ≤ ind q + ind r := by
  by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> simp_all

theorem sum_ind_nonneg (s : Finset ι) (P : ι → Prop) : 0 ≤ ∑ i ∈ s, ind (P i) := sum_nonneg fun _ _ => ind_nonneg _

theorem ind_exists_le [Fintype ι] (P : ι → Prop) : ind (∃ i, P i) ≤ ∑ i, ind (P i) := by
  by_cases h : ∃ i, P i
  · exact (ind_mono fun _ => h.choose_spec).trans (single_le_sum (fun i _ => ind_nonneg (P i)) (mem_univ _))
  · exact (ind_of_not h).trans_le (sum_ind_nonneg _ _)

theorem ind_not (p : Prop) : ind (¬p) = 1 - ind p := by by_cases h : p <;> simp [h]

theorem ind_and (p q : Prop) : ind (p ∧ q) = ind p * ind q := by by_cases h : p <;> simp [h]

theorem sum_ind_mul (s : Finset ι) (P : ι → Prop) [DecidablePred P] (φ : ι → ℝ) :
    ∑ i ∈ s, ind (P i) * φ i = ∑ i ∈ s with P i, φ i := by
  simp only [ind_eq_ite, boole_mul, sum_filter]

theorem sum_ind (s : Finset ι) (P : ι → Prop) [DecidablePred P] : ∑ i ∈ s, ind (P i) = #{i ∈ s | P i} := by
  simp only [ind_eq_ite, sum_boole]

theorem sum_subtype_eq_sum_ind [Fintype ι] (P : ι → Prop) [Fintype {i // P i}] (φ : ι → ℝ) :
    ∑ i : {i // P i}, φ i = ∑ i, ind (P i) * φ i := by
  classical
  rw [sum_ind_mul, sum_subtype (p := P) _ (by simp) φ]

theorem sum_ind_mem_mul [Fintype ι] (s : Finset ι) (φ : ι → ℝ) : ∑ i, ind (i ∈ s) * φ i = ∑ i ∈ s, φ i := by
  classical
  rw [sum_ind_mul, filter_univ_mem]

theorem sum_ind_mem [Fintype ι] (s : Finset ι) : ∑ i, ind (i ∈ s) = #s := by
  simpa using sum_ind_mem_mul s fun _ => 1

theorem sum_ind_eq_mul [Fintype ι] (j : ι) (φ : ι → ℝ) : ∑ i, ind (i = j) * φ i = φ j := by
  simpa using sum_ind_mem_mul {j} φ

theorem sum_ind_eq [Fintype ι] (j : ι) : ∑ i, ind (i = j) = 1 := by
  simpa using sum_ind_eq_mul j fun _ => 1

theorem ex_ind (μ : Law ι) (P : ι → Prop) : (μ.ex fun i => ind (P i)) = μ.pr P := rfl

end FiveNGates
