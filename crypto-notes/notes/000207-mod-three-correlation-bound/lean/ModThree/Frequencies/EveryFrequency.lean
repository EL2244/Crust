import ModThree.Digit.OneDigit

/-!
# From one digit to every frequency (Theorem 3.1)

The four steps are those of the paper. The square wave of Step 4 serves for Step 1 too, which gives the constant
`πD / 2` there in place of `D²`. Step 3 removes it either way.
-/

noncomputable section

namespace ModThree

open Finset Real
open scoped BigOperators

variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω] {D E : ℕ} {P : (ι → Bool) → ZMod 2} {δ : ℝ}

/-! ## Rounding a wave to one bit -/

/-- A combination of the shifts of a square wave picks out its fundamental. -/
theorem exists_fundamental (pos : 0 < E) : ∃ c : ℂ, 2 / π * E ≤ ‖c‖ ∧
    ∀ w : ℤ, c * e (w / (2 * E)) = ∑ s ∈ range E, e (-s / (2 * E)) * bitSign (digit E (s + w)) := by
  have pos' : (0 : ℝ) < E := by exact_mod_cast pos
  let u (w : ℤ) : ℂ := e (-w / (2 * E)) * bitSign (digit E w)
  have periodic (w : ℤ) : u (w + E) = u w := by
    simp only [u, Int.cast_add, Int.cast_natCast, e_flips pos'.ne']
    simp [digit_add_self pos, bitSign_add]
  have shift (w : ℤ) : ∑ s ∈ range E, u (s + (w + 1)) = ∑ s ∈ range E, u (s + w) := by
    have := (sum_range_succ' (fun s => u (s + w)) E).symm.trans (sum_range_succ _ E)
    simpa [add_comm (E : ℤ), periodic, add_assoc, add_comm (1 : ℤ)] using this
  have constant (w : ℤ) : ∑ s ∈ range E, u (s + w) = ∑ s ∈ range E, u s := by
    induction w using Int.induction_on with
    | zero => simp
    | succ w ih => rw [shift, ih]
    | pred w ih => rw [← shift, sub_add_cancel, ih]
  refine ⟨∑ s ∈ range E, u s, ?_, fun w => ?_⟩
  · have geometric : (∑ s ∈ range E, u s) * (e (-1 / (2 * E)) - 1) = -2 := by
      rw [sum_mul, sum_congr rfl (g := fun s : ℕ => e (-(s + 1 : ℕ) / (2 * E)) - e (-s / (2 * E))) fun s hs => ?_,
        sum_range_sub fun s : ℕ => e (-s / (2 * E)), e_congr (t := 1 / 2) (-1) (by push_cast; field_simp; ring), e_half]
      · norm_num
      · simp [u, digit_eq_of_mem 0 (D := E) (L := s) (by omega) (by grind), mul_sub, ← e_add, add_div, add_comm]
    have size := congrArg norm geometric
    rw [norm_mul, norm_e_sub_one] at size
    have : |sin (π * (-1 / (2 * E)))| ≤ π / (2 * E) := abs_sin_le_abs.trans_eq (by
      rw [neg_div, mul_neg, abs_neg, mul_one_div, abs_of_pos (div_pos pi_pos (by linarith))])
    calc 2 / π * E = ‖∑ s ∈ range E, u s‖ * (2 * |sin (π * (-1 / (2 * E)))|) / π * E := by rw [size]; simp
      _ ≤ ‖∑ s ∈ range E, u s‖ * (2 * (π / (2 * E))) / π * E := by gcongr
      _ = _ := by field_simp
  · rw [← constant w, sum_mul]
    refine sum_congr rfl fun s _ => ?_
    rw [mul_right_comm, ← e_add]
    congr 2
    push_cast
    ring

/-- Whatever correlates with the wave `e(L / 2E)` correlates at least `2 / π` as well with the digit worth `E` of some
shift of `L`. -/
theorem rounding (pos : 0 < E) (g : Ω → ℂ) (L : Ω → ℤ) : ∃ s : ℕ,
    2 / π * ‖𝔼 x, g x * e (L x / (2 * E))‖ ≤ ‖𝔼 x, g x * bitSign (digit E (s + L x))‖ := by
  obtain ⟨c, large, fundamental⟩ := exists_fundamental pos
  obtain ⟨s, -, best⟩ := (range E).exists_max_image (fun s : ℕ => ‖𝔼 x, g x * bitSign (digit E (s + L x))‖)
    ⟨0, mem_range.2 pos⟩
  have average := norm_expect_le_of_eq_sum (F := fun x => c * (g x * e (L x / (2 * E)))) _ (fun s : ℕ => e (-s / (2 * E))) _
    (fun x => by simp only [mul_left_comm _ (g x), fundamental, mul_sum]) best
  simp only [← mul_expect, norm_mul, norm_e, sum_const, card_range, nsmul_eq_mul, mul_one] at average
  refine ⟨s, le_of_mul_le_mul_left (le_trans ?_ average) (by exact_mod_cast pos)⟩
  rw [← mul_assoc, mul_comm (E : ℝ)]
  exact mul_le_mul_of_nonneg_right large (norm_nonneg _)

/-! ## The four steps -/

/-- **Step 1: the hardest frequencies.** Each bit may have its own odd multiple of `1 / 2D`. -/
theorem hardest_frequencies (hD : D.isPowerOfTwo) (hP : HasCubeDegreeLE P (D - 1)) {c : ι → ℤ} (odd : ∀ i, Odd (c i)) :
    ‖𝔼 x, bitSign (P x) * e ((∑ i, c i * bit (x i) : ℤ) / (2 * D))‖ ≤
      π / 2 * (D * cos (π / (2 * D)) ^ Fintype.card ι) := by
  obtain ⟨s, rounded⟩ := rounding (Nat.pos_of_isPowerOfTwo hD) (fun x => bitSign (P x)) fun x => ∑ i, c i * bit (x i)
  have lower : HasCubeDegreeLE (fun x => digit D (s + ∑ i, c i * bit (x i)) - sigma D x) (D - 1) := by
    obtain ⟨a, rfl⟩ := hD
    exact degree_digit_sub_sigma _ _ odd
  have hard := digit_correlation_le hD (hP.add lower)
  simp only [add_left_comm (sigma D _), add_sub_cancel, bitSign_add (P _)] at hard
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_expect, Complex.norm_real, norm_eq_abs] at rounded
  rw [← inv_div, le_inv_mul_iff₀ (div_pos two_pos pi_pos)]
  exact rounded.trans hard

/-- **Step 2: blending** the two hardest frequencies next to `j / D + δ`. -/
theorem correlation_le_const_mul (hD : D.isPowerOfTwo) (two_le : 2 ≤ D) (hP : HasCubeDegreeLE P (D - 1)) (j : ℤ)
    (near : |δ| ≤ 1 / (2 * D)) : correlation P (j / D + δ) ≤ π / 2 * D * cos (π * δ) ^ Fintype.card ι := by
  have : (2 : ℝ) ≤ D := by exact_mod_cast two_le
  have pos : (0 : ℝ) < 1 / (2 * D) := one_div_pos.2 (by linarith)
  have lt : (1 / (2 * D) : ℝ) < 1 / 2 := one_div_lt_one_div_of_lt two_pos (by linarith)
  have cos_pos := cos_pi_mul_pos ((abs_of_pos pos).trans_lt lt)
  simp only [correlation_eq, cast_weight, mul_sum]
  refine (blending _ _ (M := π / 2 * (D * cos (π / (2 * D)) ^ Fintype.card ι)) pos lt near fun s => ?_).trans_eq ?_
  · have neighbours (x : ι → Bool) : ∑ i, (j / D + sign (s i) * (1 / (2 * D)) : ℝ) * bit (x i) =
        (∑ i, (2 * (j - bit (s i)) + 1) * bit (x i) : ℤ) / (2 * D) := by
      push_cast [sum_div, sign_eq]
      exact sum_congr rfl fun i _ => by ring
    simp only [neighbours]
    exact hardest_frequencies hD hP fun i => ⟨_, rfl⟩
  · rw [mul_one_div] at cos_pos ⊢
    rw [div_pow]
    field_simp

/-- The sum of `k` copies of `P`, on disjoint sets of bits, has the `k`-th power of its correlation. -/
theorem correlation_copies (P : (ι → Bool) → ZMod 2) (θ : ℝ) (k : ℕ) :
    correlation (fun x : Fin k × ι → Bool => ∑ a, P fun i => x (a, i)) θ = correlation P θ ^ k := by
  rw [correlation_eq, correlation_eq, ← norm_pow, expect_pow, Fintype.piFinset_univ]
  refine congrArg _ (Fintype.expect_equiv (Equiv.curry (Fin k) ι Bool).symm _ _ fun x => ?_).symm
  simp [bitSign_sum, prod_mul_distrib, ← e_sum, cast_weight, Fintype.sum_prod_type, mul_sum]

/-- **Step 3: removing the constant,** by taking many copies. -/
theorem correlation_le (hD : D.isPowerOfTwo) (two_le : 2 ≤ D) (hP : HasCubeDegreeLE P (D - 1)) (j : ℤ)
    (near : |δ| ≤ 1 / (2 * D)) : correlation P (j / D + δ) ≤ cos (π * δ) ^ Fintype.card ι := by
  have : (2 : ℝ) ≤ D := by exact_mod_cast two_le
  have pos := pow_pos (cos_pi_mul_pos (near.trans_lt (one_div_lt_one_div_of_lt two_pos (by linarith)))) (Fintype.card ι)
  by_contra! larger
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (π / 2 * D) ((one_lt_div pos).2 larger)
  have copies := correlation_le_const_mul hD two_le (.sum (I := univ) fun (a : Fin k) _ => degree_rename hP (a, ·)) j near
  rw [correlation_copies, Fintype.card_prod, Fintype.card_fin, pow_mul'] at copies
  rw [div_pow, lt_div_iff₀ (pow_pos pos k)] at hk
  exact hk.not_ge copies

/-- **Step 4: the symmetric polynomial** is the digit worth `D / 2` of `s - j|x|`, for a suitable `s`. -/
theorem exists_counting_polynomial (hD : D.isPowerOfTwo) (two_le : 2 ≤ D) (j : ℤ) (δ : ℝ) :
    ∃ P : (ι → Bool) → ZMod 2, CountsModulo D P ∧ HasCubeDegreeLE P (D / 2) ∧
      2 / π * cos (π * δ) ^ Fintype.card ι ≤ correlation P (j / D + δ) := by
  obtain ⟨a, double⟩ : ∃ a, D = 2 * 2 ^ a := by
    obtain ⟨_ | a, rfl⟩ := hD
    exacts [by omega, ⟨a, pow_succ' _ _⟩]
  have pos := Nat.two_pow_pos a
  obtain ⟨s, rounded⟩ := rounding pos (fun x : ι → Bool => e ((j / D + δ) * weight x)) fun x => -j * weight x
  refine ⟨fun x => digit (2 ^ a) (s + -j * weight x), fun x y same => digit_congr pos ?_, ?_, ?_⟩
  · subst double
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, (ZMod.natCast_eq_natCast_iff' _ _ _).2 same]
  · simpa only [cast_weight, mul_sum] using (degree_digit a s fun _ : ι => -j).mono (by omega : _ ≤ D / 2)
  · have cancel (w : ℕ) : e ((j / D + δ) * w) * e ((-j * w : ℤ) / (2 * (2 ^ a : ℕ))) = e (δ * w) := by
      rw [← e_add, double]
      congr 1
      push_cast
      ring
    simp only [cancel, norm_mean_wave, ← abs_pow, mul_comm (e _) (bitSign _ : ℝ)] at rounded
    rw [correlation_eq]
    exact le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) (div_pos two_pos pi_pos).le) rounded

/-- The nearest multiple of `1 / D` is found by rounding. -/
theorem mismatch_eq (D : ℕ) (θ : ℝ) : mismatch D θ = |θ - round (D * θ) / D| := by
  rw [mismatch, ← QuotientAddGroup.norm_mk, AddCircle.norm_eq, one_div, inv_inv, div_eq_mul_inv]

/-- **Theorem 3.1.** -/
theorem every_frequency : EveryFrequency := fun n D θ hD two_le => by
  have pos : (0 : ℝ) < D := by positivity
  let j := round (D * θ)
  have near : |θ - j / D| ≤ 1 / (2 * D) := by
    rw [show θ - j / D = (D * θ - j) / D by field_simp, abs_div, abs_of_pos pos, ← div_div]
    exact div_le_div_of_nonneg_right (abs_sub_round _) pos.le
  rw [show cos (π * mismatch D θ) = cos (π * (θ - j / D)) by
    rw [← cos_abs (π * (θ - _)), abs_mul, abs_of_pos pi_pos, mismatch_eq]]
  exact ⟨fun P hP => by simpa using correlation_le hD two_le hP j near,
    by simpa using exists_counting_polynomial (ι := Fin n) hD two_le j (θ - j / D)⟩

/-- Apply Theorem 3.1 with `d < D ≤ 2d`. -/
theorem symmetric_is_nearly_optimal : SymmetricIsNearlyOptimal := fun n d θ => by
  rcases d.eq_zero_or_pos with rfl | pos
  · refine ⟨0, fun _ => 0, le_rfl, fun _ _ _ => rfl, .const 0, fun P hP => ?_⟩
    obtain ⟨a, constant⟩ := hasDegreeLEIn_zero_iff.1 hP
    exact le_trans (by simp [correlation, constant, ← mul_expect]) <|
      le_mul_of_one_le_left (norm_nonneg _) (by linarith [two_le_pi])
  obtain ⟨D, hD, above, below⟩ := exists_powerOfTwo pos
  obtain ⟨upper, P, counts, degree, lower⟩ := every_frequency n D θ hD (by omega)
  obtain ⟨a, power⟩ := hD
  refine ⟨a, P, by omega, power ▸ counts, degree.mono (by omega), fun Q hQ => (upper Q (hQ.mono (by omega))).trans ?_⟩
  rwa [← inv_div 2 π, le_inv_mul_iff₀ (div_pos two_pos pi_pos)]

end ModThree
