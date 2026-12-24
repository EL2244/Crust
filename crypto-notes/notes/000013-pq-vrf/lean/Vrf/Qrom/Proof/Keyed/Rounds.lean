import Vrf.Qrom.Statement.Keyed
/-! # From layers and batches counted apart to the form in work -/
noncomputable section
namespace Vrf.Qrom.Keyed
open Classical Common Quantum Vrf.Core

theorem mass_nonneg' {α : Type} (p : PMF α) (T : Set α) : 0 ≤ Core.mass p T := ENNReal.toReal_nonneg
theorem mass_le_one {α : Type} (p : PMF α) (T : Set α) : Core.mass p T ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by
    rw [ENNReal.ofReal_one, ← (p.toOuterMeasure_apply_eq_one_iff Set.univ).2 (Set.subset_univ _)]
    exact p.toOuterMeasure.mono (Set.subset_univ _))
/-- Either the split value is the smaller one, or the value in work passes 1. -/
theorem split_le (q d h b : ℕ) (ε η : ℝ) (hε : 0 ≤ ε) : let W := work q (max d b) h
    2 * √(max (2 * ε) η * q * d) + √(8 * ε * q * b) + max (2 * ε) η * h ≤ √(8 * W * ε) + √(W * (η - 2 * ε)) ∨
    1 ≤ √(8 * W * ε) + √(W * (η - 2 * ε)) := by
  intro W
  set u := √(2 * ε); set v := √(η - 2 * ε); set x := √(h : ℝ); set y := √((q : ℝ) * max (d : ℝ) b)
  have u0 : 0 ≤ u := Real.sqrt_nonneg _; have v0 : 0 ≤ v := Real.sqrt_nonneg _
  have x0 : 0 ≤ x := Real.sqrt_nonneg _; have y0 : 0 ≤ y := Real.sqrt_nonneg _
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have eu : u ^ 2 = 2 * ε := Real.sq_sqrt (by linarith)
  have ex : x ^ 2 = h := Real.sq_sqrt (Nat.cast_nonneg _)
  have ey : y ^ 2 = q * max (d : ℝ) b := Real.sq_sqrt (mul_nonneg q0 ((Nat.cast_nonneg _).trans (le_max_left _ _)))
  have eμ : max (2 * ε) η = u ^ 2 + v ^ 2 := by
    rcases le_total η (2 * ε) with c | c
    · rw [max_eq_left c, eu, show v = 0 from Real.sqrt_eq_zero_of_nonpos (by linarith)]; ring
    · rw [max_eq_right c, eu, Real.sq_sqrt (by linarith)]; ring
  have eW : W = (x + 2 * y) ^ 2 := rfl
  have a1 : √(8 * W * ε) = (x + 2 * y) * (2 * u) := by
    rw [← Real.sqrt_sq (show 0 ≤ (x + 2 * y) * (2 * u) by positivity), eW]; congr 1; rw [mul_pow, mul_pow, eu]; ring
  have a2 : √(W * (η - 2 * ε)) = (x + 2 * y) * v := by
    rw [eW, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have dy : (q : ℝ) * d ≤ y ^ 2 := ey ▸ mul_le_mul_of_nonneg_left (le_max_left _ _) q0
  have dz : (q : ℝ) * b ≤ y ^ 2 := ey ▸ mul_le_mul_of_nonneg_left (le_max_right _ _) q0
  have b1 : √(max (2 * ε) η * q * d) ≤ (u + v) * y := Real.sqrt_le_iff.2 ⟨by positivity, by
    rw [eμ, mul_assoc, mul_pow]
    exact mul_le_mul (by nlinarith [mul_nonneg u0 v0]) dy (by positivity) (by positivity)⟩
  have b2 : √(8 * ε * q * b) ≤ 2 * u * y := Real.sqrt_le_iff.2 ⟨by positivity, by
    rw [mul_pow, mul_pow, eu, mul_assoc (8 * ε)]; nlinarith⟩
  rw [a1, a2, eμ, ← ex]
  rw [eμ] at b1
  have xu := mul_nonneg x0 u0; have xv := mul_nonneg x0 v0; have yu := mul_nonneg y0 u0; have yv := mul_nonneg y0 v0
  by_cases c : 1 ≤ x * (2 * u + v)
  · right; nlinarith
  · left
    have c1 : x * u ≤ 1 := by nlinarith
    have c2 : x * v ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left c1 xu, mul_le_mul_of_nonneg_left c2 xv]
theorem rounds_of_split
    (H : Played fun q d h b Q ε η => 2 * √(max (2 * ε) η * q * d) + √(8 * ε * q * b) + max (2 * ε) η * h + 2 * Q * ε) :
    Played fun q d h b Q ε η => let W := work q (max d b) h; √(8 * W * ε) + √(W * (η - 2 * ε)) + 2 * Q * ε := by
  intro K Sec T G α M U RG _ _ _ ν test E a A q d h b Q ε η V tab hε hη hA hb
  have s := H K Sec T G α M U RG ν test E a A q d h b Q ε η V tab hε hη hA hb
  have β : 0 ≤ chance ν test E false A fun r => Bad ν Q ε r.2.1 r.2.2 := mass_nonneg' _ _
  have e : 0 ≤ 2 * (Q : ℝ) * ε := by positivity
  rcases split_le q d h b ε η hε with c | c
  · dsimp only at s c ⊢; linarith
  · have p1 : 0 ≤ chance ν test E true A V := mass_nonneg' _ _
    have p2 : chance ν test E true A V ≤ 1 := mass_le_one _ _
    have p3 : 0 ≤ chance ν test E false A V := mass_nonneg' _ _
    have p4 : chance ν test E false A V ≤ 1 := mass_le_one _ _
    dsimp only at c ⊢
    rw [abs_le]; constructor <;> linarith
end Vrf.Qrom.Keyed
