import ModThree.Statements
import ModThree.Digit.Stripes
import ModThree.Rank.Multiplication
import ModThree.Background.Waves
import Shared.Algebra.Hamming

/-! # The first digit out of reach (Theorem 2.3) -/

noncomputable section

namespace ModThree

open Finset Algebra Real
open scoped BigOperators

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] {D : ℕ} {P : (ι → Bool) → ZMod 2}

/-- The lower digits of the weight are within reach, and the next is `σ_D`. Both claims come from Lucas's theorem. -/
theorem counting_in_binary : CountingInBinary := by
  rintro n _ ⟨a, rfl⟩
  refine ⟨fun P => CountsModulo.degree, fun x => ?_⟩
  rw [sigma_eq_choose, choose_eq_digit, digit, ← Int.natCast_div, Int.cast_natCast, ← ZMod.natCast_mod]
  rcases Nat.mod_two_eq_zero_or_one (weight x / 2 ^ a) with h | h <;> simp [h, Nat.odd_iff]

/-! ## Multiplication in the basis of monomials -/

/-- The degree of the monomial `x^S`. -/
abbrev size (S : Finset ι) : ℤ := #S

theorem leftMulMatrix_monomial (R S T : Finset ι) :
    leftMulMatrix (monomialBasis ι K) (monomial R) T S = if R ∪ S = T then 1 else 0 := by
  rw [leftMulMatrix_eq_repr_mul, monomialBasis_apply, monomial_mul, ← monomialBasis_apply, Module.Basis.repr_self_apply]

theorem raises_monomialBasis {P : (ι → Bool) → K} {d : ℕ} (hP : HasCubeDegreeLE P d) :
    Raises size (leftMulMatrix (monomialBasis ι K) P) d := by
  refine raises_of_degree (fun i T S lt => ?_) hP
  rw [show (fun x : ι → Bool => (cubePoint x i : K)) = monomial {i} by ext; simp [monomial, cubePoint, bit],
    leftMulMatrix_monomial, ite_eq_right]
  grind

/-- The leading blocks of multiplication by `σ_D` are the inclusion matrices. -/
theorem leftMulMatrix_sigma {S T : Finset ι} (h : #T = #S + D) :
    leftMulMatrix (monomialBasis ι (ZMod 2)) (sigma D) T S = if S ⊆ T then 1 else 0 := by
  rw [show sigma D = ∑ R ∈ (univ : Finset ι).powersetCard D, monomial R from
    funext fun x => by rw [sigma, MvPolynomial.eval_esymm, Finset.sum_apply]; rfl, map_sum, Matrix.sum_apply]
  simp only [leftMulMatrix_monomial]
  split_ifs with sub
  · have card : #(T \ S) = D := by rw [card_sdiff_of_subset sub]; omega
    rw [sum_eq_single_of_mem (T \ S) (by simpa using card), ite_eq_left (sdiff_union_of_subset sub)]
    exact fun R hR ne => ite_eq_right fun eq => ne (eq_of_subset_of_card_le (by grind) (by simp_all)).symm
  · exact sum_eq_zero fun R _ => ite_eq_right fun eq : R ∪ S = T => sub (eq ▸ subset_union_right)

/-! ## The number of mistakes -/

/-- Every `P` of degree less than `D` makes at least as many mistakes as there are blue inputs. -/
theorem card_blue_le_mistakes (hD : D.isPowerOfTwo) (hP : HasCubeDegreeLE P (D - 1)) :
    Nat.card {x : ι → Bool // Blue (Fintype.card ι) D (weight x)} ≤ hammingDist P (sigma D) := by
  have pos : 0 < D := Nat.pos_of_isPowerOfTwo hD
  let A := leftMulMatrix (monomialBasis ι (ZMod 2)) (sigma D - P)
  have staircase : Raises size A D :=
    raises_monomialBasis ((HasDegreeLEIn.of_eval MvPolynomial.totalDegree_esymm_le).sub (hP.mono (by omega)))
  -- `P` does not reach the leading blocks.
  have blocks (j : ℕ) : inclusionMatrix ι (ZMod 2) j (j + D) = (leadingBlock size A D j).submatrix (↑) (↑) := by
    ext ⟨T, hT : #T = _⟩ ⟨S, rfl⟩
    simp [inclusionMatrix, leadingBlock, A, size, hT, leftMulMatrix_sigma hT,
      raises_monomialBasis hP T S (by unfold size; omega)]
  calc _ = ∑ j ∈ range (Fintype.card ι + 1 - D), (inclusionMatrix ι (ZMod 2) j (j + D)).rank :=
        (sum_rank_eq_card_blue hD).symm
    _ ≤ ∑ j ∈ range (Fintype.card ι + 1 - D), (leadingBlock size A D j).rank :=
      sum_le_sum fun j _ => blocks j ▸ Matrix.rank_submatrix_le _ _ _
    _ ≤ A.rank := by simpa using staircase.sum_rank_leadingBlock_le ((range _).map ⟨Nat.cast, Nat.cast_injective⟩)
    _ = _ := by rw [rank_leftMulMatrix, hammingDist_comm, hammingDist_eq_hammingNorm_sub]

/-- Count modulo `D`, guess that the weight is in the middle stripe, and answer with the digit of that guess. -/
theorem counting_errs_on_blue : CountingErrsOnBlue := fun n D hD => by
  have pos : 0 < D := Nat.pos_of_isPowerOfTwo hD
  simp only [blue_iff pos]
  generalize (n + 2 - D : ℤ) / 2 = m
  -- Both `σ_D` and the colour flip whenever the weight grows by `D`.
  have periodic : Function.Periodic (fun w : ℕ => digit D w - digit D (w - m)) D := fun w => by
    simp [add_sub_right_comm (w : ℤ), digit_add_self pos]
  refine ⟨_, countsModulo_comp D fun w => digit D w - digit D (w - m), fun x => ?_⟩
  obtain ⟨a, rfl⟩ := hD
  rw [periodic.map_mod_nat, sigma_eq_choose, choose_eq_digit, Ne, sub_eq_self]

/-! ## The correlation -/

/-- If `ψ` changes sign whenever its argument grows by `D`, its Fourier expansion has only the `D` odd multiples of
`1 / 2D` as frequencies. -/
theorem exists_fourier_expansion [NeZero D] (ψ : ℕ → ℂ) (bounded : ∀ w, ‖ψ w‖ ≤ 1) (flips : ψ.Antiperiodic D) :
    ∃ a : ZMod D → ℂ, (∀ c, ‖a c‖ ≤ 1) ∧ ∀ w : ℕ, ψ w = ∑ c, a c * e ((2 * c.val + 1) / (2 * D) * w) := by
  have nonzero : (D : ℝ) ≠ 0 := NeZero.ne _
  let g (w : ℕ) := ψ w * e (-w / (2 * D))
  have periodic : g.Periodic D := fun w => by simp only [g, flips w, Nat.cast_add, e_flips nonzero, neg_mul_neg]
  let a (c : ZMod D) := 𝔼 s : ZMod D, ZMod.stdAddChar (-(s * c)) * g s.val
  have inversion (w : ℕ) : ∑ c : ZMod D, a c * ZMod.stdAddChar (c * (w : ZMod D)) = g w := by
    rw [← periodic.map_mod_nat, ← ZMod.val_natCast, ← congrFun (ZMod.dft.symm_apply_apply fun s : ZMod D => g s.val) w,
      ZMod.invDFT_apply, smul_sum]
    refine sum_congr rfl fun c _ => ?_
    simp only [a, ZMod.dft_apply, Fintype.expect_eq_sum_div_card, ZMod.card, smul_eq_mul]
    ring
  refine ⟨a, fun c => norm_expect_le_of_forall_le fun s => ?_, fun w => ?_⟩
  · simpa [g, AddChar.norm_apply] using bounded s.val
  · rw [show ψ w = g w * e (w / (2 * D)) by simp [g, mul_assoc, ← e_add, neg_div], ← inversion, sum_mul]
    refine sum_congr rfl fun c _ => ?_
    rw [show c * w = ((c.val * w : ℕ) : ℤ) by rw [Int.cast_natCast, Nat.cast_mul, ZMod.natCast_zmod_val],
      stdAddChar_intCast, mul_assoc, ← e_add, Int.cast_natCast, Nat.cast_mul]
    congr 2
    field_simp

/-- At each of these frequencies, a bit multiplies the size of the mean by at most `cos (π / 2D)`. -/
theorem abs_cos_odd_le {c : ℕ} (lt : c < D) : |cos (π * ((2 * c + 1) / (2 * D)))| ≤ cos (π / (2 * D)) := by
  have lt : (c : ℝ) + 1 ≤ D := by exact_mod_cast lt
  have nonneg : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have pos : 0 < π / (2 * D) := div_pos pi_pos (by linarith)
  have whole : π = π / (2 * D) * (2 * D) := (div_mul_cancel₀ _ (by linarith)).symm
  rw [show π * ((2 * c + 1) / (2 * D)) = π / (2 * D) * (2 * c + 1) by ring, abs_le', ← cos_pi_sub]
  generalize π / (2 * D) = τ at *
  constructor <;> apply cos_le_cos_of_nonneg_of_le_pi pos.le <;> nlinarith only [lt, nonneg, pos, whole]

/-- So such a function of the weight has a mean of size at most `D cosⁿ (π / 2D)`. -/
theorem norm_mean_le_of_antiperiodic (pos : 0 < D) (ψ : ℕ → ℂ) (bounded : ∀ w, ‖ψ w‖ ≤ 1) (flips : ψ.Antiperiodic D) :
    ‖𝔼 x : ι → Bool, ψ (weight x)‖ ≤ D * cos (π / (2 * D)) ^ Fintype.card ι := by
  have : NeZero D := ⟨pos.ne'⟩
  obtain ⟨a, small, expansion⟩ := exists_fourier_expansion ψ bounded flips
  calc _ ≤ (∑ c, ‖a c‖) * cos (π / (2 * D)) ^ Fintype.card ι :=
        norm_expect_le_of_eq_sum univ a _ (fun x => expansion (weight x)) fun c _ =>
          (norm_mean_wave _).trans_le (pow_le_pow_left₀ (abs_nonneg _) (abs_cos_odd_le c.val_lt) _)
    _ ≤ _ := mul_le_mul_of_nonneg_right ((sum_le_sum fun c _ => small c).trans (by simp))
          (pow_nonneg ((abs_nonneg _).trans (abs_cos_odd_le pos)) _)

/-- A polynomial of degree less than `D` has correlation at most `D cosⁿ (π / 2D)` with `σ_D`. -/
theorem digit_correlation_le (hD : D.isPowerOfTwo) (hP : HasCubeDegreeLE P (D - 1)) :
    |𝔼 x, bitSign (sigma D x + P x)| ≤ D * cos (π / (2 * D)) ^ Fintype.card ι := by
  have pos : 0 < D := Nat.pos_of_isPowerOfTwo hD
  let colour (w : ℕ) := digit D (w - (Fintype.card ι + 2 - D) / 2)
  have one_sided {P : (ι → Bool) → ZMod 2} (hP : HasCubeDegreeLE P (D - 1)) :
      𝔼 x, bitSign (sigma D x + P x) ≤ 𝔼 x : ι → Bool, bitSign (colour (weight x)) := by
    have mistakes : hammingDist (fun x : ι → Bool => colour (weight x)) (fun _ => 0) ≤ hammingDist P (sigma D) := by
      simpa only [blue_iff pos, Nat.card_eq_fintype_card, Fintype.card_subtype, hammingDist] using card_blue_le_mistakes hD hP
    calc _ = 𝔼 x, bitSign (P x) * bitSign (sigma D x) := by simp only [bitSign_add, mul_comm]
      _ ≤ 𝔼 x : ι → Bool, bitSign (colour (weight x)) * bitSign (0 : ZMod 2) := by
        simp only [expect_bitSign_mul, dens_agree]
        gcongr
      _ = _ := by simp
  have stripes := norm_mean_le_of_antiperiodic (ι := ι) pos (fun w => bitSign (colour w)) (by simp) fun w => by
    simp [colour, add_sub_right_comm (w : ℤ), digit_add_self pos, bitSign_add]
  rw [← Complex.ofReal_expect, Complex.norm_real, norm_eq_abs] at stripes
  refine le_trans (abs_le'.2 ⟨one_sided hP, ?_⟩) ((le_abs_self _).trans stripes)
  simpa [← add_assoc, bitSign_add _ 1, expect_neg_distrib] using one_sided (hP.add (.const 1))

/-- **Theorem 2.3.** -/
theorem one_digit : OneDigit := fun n D hD => by
  obtain ⟨best, counts, mistakes⟩ := counting_errs_on_blue n D hD
  refine ⟨⟨⟨best, (counting_in_binary n D hD).1 best counts, ?_⟩, ?_⟩,
    fun P hP => by simpa [neg_one_pow_val] using digit_correlation_le hD hP⟩
  · simp only [← mistakes, Nat.card_eq_fintype_card, Fintype.card_subtype, hammingDist]
  · rintro _ ⟨P, hP, rfl⟩
    simpa only [Fintype.card_fin] using card_blue_le_mistakes hD hP

end ModThree
