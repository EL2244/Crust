import Majority.Statements.Formulas
import Majority.ParityShrinkage.OneScale
import Majority.ParityShrinkage.Scales
import Shared.LinearAlgebra.Logb

/-!
# Shrinkage with parity leaves (Section 13)

At a rate p, the formula is cut into segments, which are decision lists whose members have size at most l₂ ≫ 1/p².

* `Defects`: if the band of gates around the size 1/p² has little slack, then nearly all members restrict to the class
  𝒦, and each of those takes five parity leaves.
* `DefectiveSegments`: the segments with another member cost little.
* `OneScale`: few members survive the restriction, provided that those of size near 1/p² have little Φ.
* `Waste` and `Scales`: whatever Φ they do have is wasted, like the slack of the band. A formula cannot waste much at
  every scale, so some rate is good in both respects.

Where the paper takes square roots and uses the Cauchy–Schwarz inequality, we keep every bound linear in the size, in Φ
and in the slack, so that it can be added up along the formula. This also gives a smaller exponent than the paper's
400000.
-/

namespace Majority
open Complexity

namespace Parameters
variable {ι : Type} [Fintype ι] [DecidableEq ι] (P : Parameters)

/-- **Proposition 13.1.** At one of the first γ⁻¹³ scales, a formula shrinks by O(ε p²) or was small to begin with. -/
theorem exists_scale_shrinks (F : DeMorganFormula ι) : ∃ k : ℕ, k < 1 / P.γ ^ 13 ∧
    ((ℛ ι (P.rate k)).ex fun ρ => Lxor (F.eval ↾ ρ)) ≤ 3507 * C₀ * P.ε * P.rate k ^ 2 * F.size + P.l₂ (P.rate k) := by
  have hC := one_le_C₀; have hε := P.ε_pos
  obtain ⟨k, hk, good⟩ := P.exists_good_scale F
  refine ⟨k, hk, ?_⟩
  rcases le_or_gt (F.size : ℝ) (P.l₂ (P.rate k)) with small | large
  · refine le_add_of_nonneg_of_le (by positivity) (Law.ex_le_const _ fun ρ => ?_)
    exact (Lxor_le_L _).trans <| (L_restrict_le _ ρ).trans <| (Nat.cast_le.2 (L_le_size F)).trans small
  refine le_add_of_le_of_nonneg ?_ (div_nonneg P.W_pos.le (sq_nonneg _))
  have factor : 1 ≤ 20 / P.ε ^ 11 :=
    (one_le_div (by positivity)).2 ((pow_le_one₀ hε.le (by linarith [P.ε_le])).trans (by norm_num))
  calc _ ≤ _ := P.ex_Lxor_le (P.rate_pos k) (P.rate_le k) large
    _ ≤ P.rate k ^ 2 * (167 * C₀ * P.ε * F.size + 20 / P.ε ^ 11 * P.loss k F) := by
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      rw [loss]
      linarith [le_mul_of_one_le_left (mul_nonneg P.price_pos.le (P.bandSlack_nonneg (p := P.rate k) F)) factor]
    _ ≤ P.rate k ^ 2 * (167 * C₀ * P.ε * F.size + 20 / P.ε ^ 11 * (167 * C₀ * P.η * F.size)) := by gcongr
    _ = _ := by rw [P.η_eq]; field_simp; ring

/-- At these scales, 1/p and the upper edge of the band are at most exponential in a power of 1/γ. -/
theorem scale_le {k : ℕ} (hk : k < 1 / P.γ ^ 13) : 1 / P.rate k ≤ P.l₂ (P.rate k) ∧ P.l₂ (P.rate k) ≤ 2 ^ (P.γ⁻¹ ^ 17) := by
  have hp := P.rate_pos k; have hγ := P.γ_pos
  refine ⟨div_le_div₀ P.W_pos.le P.one_le_W (by positivity) (by nlinarith [P.rate_le k, P.γ_le_one]), ?_⟩
  have two : 2 ≤ P.γ⁻¹ := le_inv_of_le_inv₀ hγ (by linarith [P.γ_le_η, P.η_le])
  have hW : P.W ≤ P.γ⁻¹ := by rw [← one_div, le_div_iff₀' hγ]; exact P.γ_mul_W_le
  rw [one_div, ← inv_pow] at hk
  rw [l₂, rate, div_eq_mul_inv, ← inv_pow, ← inv_pow]
  generalize P.γ⁻¹ = u at *
  have u0 : 0 < u := by linarith
  have exp : u ≤ 2 ^ u := (Real.logb_le_iff_le_rpow one_lt_two u0).1 (Real.logb_two_le_self u0.le)
  calc _ ≤ u * (u ^ (2 * k + 1)) ^ 2 := by gcongr
    _ = u ^ (4 * k + 3) := by ring
    _ ≤ (2 ^ u) ^ (4 * k + 3) := by gcongr
    _ = 2 ^ (u * (4 * k + 3 : ℕ)) := by rw [Real.rpow_mul zero_le_two, Real.rpow_natCast]
    _ ≤ 2 ^ (u * (u ^ 3 * u ^ 13)) := by
      refine Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_left ?_ u0.le)
      have big : 1 ≤ u ^ 13 := one_le_pow₀ (by linarith)
      push_cast
      linarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_two two 3) (zero_le_one.trans big)]
    _ = _ := congrArg _ (by ring)

end Parameters

/-- The parameters can be taken to be powers of ε. -/
theorem exists_parameters {ε : ℝ} (h0 : 0 < ε) (small : C₀ * ε ≤ 1 / 2) : ∃ P : Parameters, P.ε = ε ∧ P.γ⁻¹ = ε⁻¹ ^ 6741 := by
  have half := (le_mul_of_one_le_left h0.le one_le_C₀).trans small
  have base : 2 / ε ^ 12 ≤ ε⁻¹ ^ 13 := by
    rw [pow_succ' ε⁻¹, inv_pow, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (le_inv_of_le_inv₀ h0 (by linarith)) (by positivity)
  obtain ⟨B, B0, large, eq⟩ : ∃ B > 0, (2 / ε ^ 12) ^ 513 ≤ B ∧ ε⁻¹ ^ 6741 = B * ε⁻¹ ^ 72 :=
    ⟨(ε⁻¹ ^ 13) ^ 513, pow_pos (by positivity) _, pow_le_pow_left₀ (by positivity) base _, by rw [← pow_mul, ← pow_add]⟩
  refine ⟨⟨ε, ε ^ 12, B / ε ^ 48, _, h0, small, rfl, large.trans_eq (by field_simp), rfl⟩, rfl, ?_⟩
  rw [eq, inv_pow]
  field_simp

/-- **Theorem 3.1.** We apply the proposition with ε² in place of ε, which absorbs its constant. -/
theorem parity_shrinkage : ParityShrinkage := by
  have hC := one_le_C₀
  refine ⟨1 / (3507 * C₀), by positivity, fun ε h0 small => ?_⟩
  intro M n f
  rw [le_div_iff₀' (by positivity)] at small
  have h1 : ε ≤ 1 := by nlinarith
  obtain ⟨P, hε, hγ⟩ := exists_parameters (pow_pos h0 2) (by nlinarith)
  obtain ⟨F, rfl, size⟩ := exists_smallest_formula f
  obtain ⟨k, hk, shrinks⟩ := P.exists_scale_shrinks F
  obtain ⟨rate, edge⟩ := P.scale_le hk
  replace edge : P.l₂ (P.rate k) ≤ M := edge.trans <| Real.rpow_le_rpow_of_exponent_le one_le_two <| by
    rw [hγ, ← inv_pow, ← pow_mul, ← pow_mul, ← Real.rpow_natCast, Real.inv_rpow h0.le, ← Real.rpow_neg h0.le]
    exact Real.rpow_le_rpow_of_exponent_ge h0 h1 (by norm_num)
  have hp := P.rate_pos k
  refine ⟨P.rate k, (one_div_le hp (Real.rpow_pos_of_pos two_pos _)).1 (rate.trans edge), (P.rate_le k).trans P.γ_le_one,
    shrinks.trans (add_le_add ?_ edge)⟩
  rw [size, hε, sq, ← mul_assoc]
  gcongr ?_ * _ * _
  exact mul_le_of_le_one_left h0.le small

end Majority
