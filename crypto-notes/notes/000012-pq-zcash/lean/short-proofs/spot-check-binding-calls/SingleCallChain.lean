import Mathlib
import WindowTheorem

open Finset

/-! ### A shape that meets the window condition: single calls of 134 bits, all checked -/
namespace SpotCheckBinding.CascadeBinding

lemma supF_one : supF 134 1 1 = 0 := by decide +kernel
lemma supF_zero : supF 134 1 0 = 134 := by decide +kernel
lemma oF_one : oF 1 = 4 := by decide +kernel

lemma term_one (θ : ℝ) : CascadePassMoment.binE (1 - 1) (2 ^ 134)
    (fun k => ((((1 : ℕ) : ℝ) + k) / ((1 : ℕ) : ℝ)) ^ θ) = 1 := by
  simp [CascadePassMoment.binE]

lemma term_zero (θ : ℝ) (h : 0 < θ) : CascadePassMoment.binE (1 - 0) (2 ^ 134)
    (fun k => ((((0 : ℕ) : ℝ) + k) / ((1 : ℕ) : ℝ)) ^ θ) = (1 / 2) ^ 134 := by
  simp [CascadePassMoment.binE, sum_range_succ, Real.zero_rpow h.ne']

/-- J strata of one call each meet the window condition at every level, for M ≤ 636 J + 432. -/
theorem single_calls (M J lam : ℕ) (hlam : 0 < lam) (hM : M ≤ 636 * J + 432) :
    WindowCondition M (fun _ => 1) (fun _ => 134) 640 J ((1 / 2) ^ 133) ((1 / 2) ^ lam) := by
  intro T hT
  have hθ : (0 : ℝ) < (lam : ℝ)⁻¹ := by positivity
  refine ⟨(lam : ℝ)⁻¹, hθ, fun c c' hc ⟨s0, h0⟩ hw => ?_⟩
  by_cases h : ∃ s : Fin J, T ≤ s.val + 1 ∧ c s = 0
  · obtain ⟨s, hs, hz⟩ := h
    rw [Real.pow_rpow_inv_natCast (by positivity) hlam.ne', ← pow_succ,
      ← mul_prod_erase _ _ (mem_filter.2 ⟨mem_univ s, hs⟩), hz, term_zero _ hθ]
    refine mul_le_of_le_one_right (by positivity) (prod_le_one₀ (fun i _ => ?_) fun i _ => ?_) <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hc i) with e | e <;> rw [e] <;>
      first | (rw [term_zero _ hθ]; first | positivity | exact pow_le_one₀ (by norm_num) (by norm_num))
            | (rw [term_one]; try exact zero_le_one)
  · exfalso
    have h1 : ∀ s < J, T ≤ s + 1 → c s = 1 := fun s hs ht => by
      have : c s ≤ 1 := hc s
      have : c s ≠ 0 := fun e => h ⟨⟨s, hs⟩, ht, e⟩
      omega
    have ha : ∀ s < J, T ≤ s + 1 → supF 134 1 (c' s) + oF 1 ≤ 4 + if s = s0 then 134 else 0 := fun s hs ht => by
      rcases h0 s with e | ⟨e, e'⟩
      · rw [e, h1 s hs ht, supF_one, oF_one]; omega
      · have : c' s = 0 := by have := h1 s hs ht; omega
        rw [this, supF_zero, oF_one, if_pos e]
    have hsum : ∑ s ∈ Ico T J, (((supF 134 1 (c' s) + oF 1 : ℕ) : ℤ) - (640 : ℕ) * c s)
        ≤ -636 * ((J - T : ℕ) : ℤ) + if s0 ∈ Ico T J then 134 else 0 := by
      calc _ ≤ ∑ s ∈ Ico T J, ((-636 : ℤ) + if s = s0 then 134 else 0) := sum_le_sum fun s hs => by
            obtain ⟨a, b⟩ := mem_Ico.1 hs
            have := ha s b (by omega)
            rw [h1 s b (by omega)]
            split_ifs at this ⊢ <;> omega
        _ = _ := by rw [sum_add_distrib, sum_ite_eq']; simp [mul_comm]
    unfold window at hw
    rcases T with _ | T
    · simp only [base] at hw
      split_ifs at hsum <;> omega
    · have := ha T (by omega) le_rfl
      simp only [base] at hw
      by_cases e : T = s0
      · rw [if_neg (by simp [← e])] at hsum; rw [if_pos e] at this; omega
      · rw [if_neg e] at this; split_ifs at hsum <;> omega

/-- At 2^19 bits, 824 strata and the last call make 825 checked calls. -/
example : WindowCondition (2 ^ 19) (fun _ => 1) (fun _ => 134) 640 824 ((1 / 2) ^ 133) ((1 / 2) ^ 128) :=
  single_calls _ _ _ (by norm_num) (by norm_num)

#print axioms single_calls
end SpotCheckBinding.CascadeBinding
