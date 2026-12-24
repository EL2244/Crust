import QuantumIdealCipher.Background.Parts

/-! # The constant 23

First we average over the random subspace (`le_of_mean_squares`). Then we divide the bits of a word between the two
kinds of test. The more frequent kind gets more of them, which turns the sum of the two costs into their geometric mean
(`exists_balanced`). -/

noncomputable section
namespace QuantumIdealCipher
open Finset

/-- A bound on `v²` for each subspace, in terms of two errors with small mean squares, gives a bound on `v`. -/
theorem le_of_mean_squares {Ω : Type} [Fintype Ω] [Nonempty Ω] {gap Δ : Ω → ℝ} {v ψ ε : ℝ} (hv : 0 ≤ v) (hψ : 0 ≤ ψ)
    (hε : 0 ≤ ε) (hgap : ∀ ω, 0 ≤ gap ω) (hΔ : ∀ ω, 0 ≤ Δ ω) (each : ∀ ω, v ^ 2 ≤ √(gap ω) * ψ + v * (49 / 10 * √(Δ ω)))
    (gaps : ∑ ω, gap ω ≤ ε ^ 2 * (4 * Fintype.card Ω * v ^ 2))
    (deviations : ∑ ω, Δ ω ≤ ε ^ 2 * (2 * Fintype.card Ω * ψ ^ 2)) : v ≤ 9 * ε * ψ := by
  rcases hv.eq_or_lt with rfl | pos
  · positivity
  have gaps : ∑ ω, √(gap ω) ≤ Fintype.card Ω * (2 * ε * v) := sum_sqrt_le hgap (by positivity) (gaps.trans_eq (by ring))
  have deviations : ∑ ω, √(Δ ω) ≤ Fintype.card Ω * (10 / 7 * ε * ψ) :=
    sum_sqrt_le hΔ (by positivity) (by linarith [mul_nonneg (Nat.cast_nonneg (Fintype.card Ω)) (sq_nonneg (ε * ψ))])
  have total := sum_le_sum fun ω (_ : ω ∈ univ) => each ω
  simp only [sum_add_distrib, ← sum_mul, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at total
  refine le_of_mul_le_mul_left ?_ (mul_pos (Nat.cast_pos.2 (Fintype.card_pos (α := Ω))) pos)
  linarith [mul_le_mul_of_nonneg_right gaps hψ, mul_le_mul_of_nonneg_right deviations hv]

/-- Two errors with a fixed product have a small sum if they are nearly equal. -/
theorem add_le_of_balanced {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (product : A ^ 2 * B ^ 2 = 2) (lower : 7 / 10 ≤ B ^ 2)
    (upper : B ^ 2 ≤ 7 / 5) : 9 * (A + B) ≤ 23 := by
  have lower : 83 / 100 ≤ B := (sq_le_sq₀ (by norm_num) hB).1 (by linarith)
  have upper : B ≤ 6 / 5 := (sq_le_sq₀ hB (by norm_num)).1 (by linarith)
  have product : A * B ≤ 142 / 100 := (sq_le_sq₀ (mul_nonneg hA hB) (by norm_num)).1 (by linarith)
  refine le_of_mul_le_mul_right ?_ (by linarith : 0 < B)
  linarith [mul_nonneg (sub_nonneg.2 lower) (sub_nonneg.2 upper)]

/-- Let `u⁴` be the number of words. An equality test that looks at about `cE u² / cU` values achieves the bound. -/
theorem errors_le_of_balanced {cE cU u t : ℝ} (hE : 0 < cE) (hU : 0 < cU) (hu : 0 < u) (ht : 0 < t)
    (lower : 7 / 10 * (cE * u ^ 2) ≤ t * cU) (upper : t * cU ≤ 7 / 5 * (cE * u ^ 2)) :
    9 * (cE * √(2 / t) + cU * √(t / u ^ 4)) ≤ 23 * √(cE * cU) / u := by
  have pos : 0 < √(cE * cU) := Real.sqrt_pos.2 (mul_pos hE hU)
  have square : √(cE * cU) ^ 2 = cE * cU := Real.sq_sqrt (by positivity)
  generalize √(cE * cU) = g at pos square
  have first : (cE * √(2 / t) * (u / g)) ^ 2 = 2 * (cE * u ^ 2) / (t * cU) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), div_pow, square]
    field_simp
  have second : (cU * √(t / u ^ 4) * (u / g)) ^ 2 = t * cU / (cE * u ^ 2) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), div_pow, square]
    field_simp
  have sum : 9 * (cE * √(2 / t) * (u / g) + cU * √(t / u ^ 4) * (u / g)) ≤ 23 := by
    refine add_le_of_balanced (by positivity) (by positivity) ?_ ?_ ?_
    · rw [first, second]
      field_simp
    · rwa [second, le_div_iff₀ (by positivity)]
    · rwa [second, div_le_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < u / g)
  rw [show 23 * g / u * (u / g) = 23 by field_simp]
  linarith

/-- Whenever the final bound says anything, some number `m` of bits for the equality tests achieves it. -/
theorem exists_balanced {cE cU : ℝ} (hE : 1 ≤ cE) (hU : 1 ≤ cU) {n : ℕ}
    (small : 23 * √(cE * cU) / 2 ^ (n / 4 : ℝ) < 2) :
    0 < n ∧ ∃ m ≤ n, 9 * (cE * √(2 / 2 ^ m) + cU * √(2 ^ m / 2 ^ n)) ≤ 23 * √(cE * cU) / 2 ^ (n / 4 : ℝ) := by
  have hu : (0 : ℝ) < 2 ^ (n / 4 : ℝ) := by positivity
  have fourth : ((2 : ℝ) ^ (n / 4 : ℝ)) ^ 4 = 2 ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, Nat.cast_ofNat, div_mul_cancel₀ _ four_ne_zero,
      Real.rpow_natCast]
  generalize (2 : ℝ) ^ (n / 4 : ℝ) = u at *
  have posE : 0 < cE := by positivity
  have posU : 0 < cU := by positivity
  -- Both costs are small beside `u²`.
  have gap : 4 * (cE * cU) ≤ u ^ 2 := by
    have root : 2 * √(cE * cU) ≤ u := by linarith [(div_lt_iff₀ hu).1 small, Real.sqrt_nonneg (cE * cU)]
    linarith [pow_le_pow_left₀ (by positivity) root 2, Real.sq_sqrt (mul_pos posE posU).le]
  have smallE : 4 * cE ≤ u ^ 2 := by linarith [mul_le_mul_of_nonneg_left hU posE.le]
  have smallU : 4 * cU ≤ u ^ 2 := by linarith [mul_le_mul_of_nonneg_left hE posU.le]
  have large : 1 ≤ 7 / 5 * (cE * u ^ 2) / cU :=
    (one_le_div posU).2 (by linarith [mul_le_mul_of_nonneg_right hE (sq_nonneg u)])
  obtain ⟨m, upper, lower⟩ := exists_nat_pow_near large one_lt_two
  rw [le_div_iff₀ posU] at upper
  rw [div_lt_iff₀ posU, pow_succ 2] at lower
  have ht : (0 : ℝ) < 2 ^ m := by positivity
  refine ⟨Nat.pos_of_ne_zero ?_, m, (pow_le_pow_iff_right₀ (one_lt_two (α := ℝ))).1 ?_, ?_⟩
  · rintro rfl
    linarith [pow_le_pow_left₀ zero_le_two (by linarith : 2 ≤ u ^ 2) 2]
  · linarith [mul_le_mul_of_nonneg_left hU ht.le, mul_le_mul_of_nonneg_right smallE (sq_nonneg u), pow_pos hu 4]
  · rw [← fourth]
    exact errors_le_of_balanced posE posU hu ht (by linarith) upper

end QuantumIdealCipher
