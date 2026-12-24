import EquivalenceEncryption.Scheme.Fourier
import Shared.Probability.Concentration.Hoeffding

/-! # Any solution decrypts (Proposition 8.4)

The cosine of the secret sum has mean 0 for a uniform table, and mean at least `2⁻ʰ` for a noisy one. By Hoeffding's inequality,
`t` tables are enough to see the difference. -/

noncomputable section
namespace EquivalenceEncryption
open Finset Matrix Real
variable {G : Symmetry} {p : OddPrime} {n B : ℕ} {I : Instance p n} {M : Table p n}

/-- The cosine that the receiver computes from one table. -/
def cosine (M U : Table p n) : ℝ := cos (2 * π * (weightedSum M U).val / p.val)

theorem ex_cosine (μ : Law (Table p n)) (M : Table p n) : μ.ex (cosine M) = (fourier μ M).re :=
  μ.ex_congr fun _ => (re_stdAddChar _).symm

/-- `4 ^ (-x)` is convex, and it agrees with `1 - x` at 0 and at 1/2. -/
theorem four_rpow_neg_le {x : ℝ} (nonneg : 0 ≤ x) (le : x ≤ 1 / 2) : exp (2 * x * -log 2) ≤ 1 - x := by
  have convex := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (-log 2)) (by linarith : 0 ≤ 1 - 2 * x) (by linarith : 0 ≤ 2 * x)
    (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, exp_zero] at convex
  rw [Real.exp_neg, exp_log two_pos] at convex
  linarith

theorem inv_two_pow_le_bias (wide : 4 ≤ B) (small : 2 * B < p.val) (n : ℕ) :
    1 / 2 ^ biasExponent n B ≤ noiseBias B (1 : 𝔽 p) ^ n := by
  have half : (5 / B ^ 2 : ℝ) ≤ 1 / 2 := le_trans (b := 5 / 4 ^ 2) (by gcongr; exact_mod_cast wide) (by norm_num)
  calc (1 / 2 ^ biasExponent n B : ℝ) = exp (biasExponent n B * -log 2) := by
        rw [exp_nat_mul, Real.exp_neg, exp_log two_pos, one_div, inv_pow]
    _ ≤ exp (10 * n / B ^ 2 * -log 2) :=
        exp_le_exp.2 (mul_le_mul_of_nonpos_right (Nat.le_ceil _) (neg_nonpos.2 (log_nonneg one_le_two)))
    _ = exp (2 * (5 / B ^ 2) * -log 2) ^ n := by rw [← exp_nat_mul]; congr 1; ring
    _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le
        ((four_rpow_neg_le (by positivity) half).trans (le_noiseBias_one (by omega) small)) n

theorem pr_decrypt_wrongly (hG : G ≠ .monomial) (wide : 4 ≤ B) (small : 2 * B < p.val) (hC : SelfDual I.1)
    (secret : Solves G I M) (bit : Bool) :
    (((tableFor B I bit).iid (Fin (tableCount n B))).pr fun U => MayDecryptTo B M U (!bit)) ≤ exp (-n) := by
  obtain rfl | pos := n.eq_zero_or_pos
  · simpa using Law.pr_le_one _ _
  have range (U : Table p n) : -1 ≤ cosine M U ∧ cosine M U ≤ 1 := ⟨neg_one_le_cos _, cos_le_one _⟩
  have margin : (0 : ℝ) ≤ 1 / 2 ^ biasExponent n B / 4 := by positivity
  have enough : (2 * Fintype.card (Fin (tableCount n B)) * (1 / 2 ^ biasExponent n B / 4) ^ 2 / (1 - -1) ^ 2 : ℝ) = n := by
    rw [Fintype.card_fin, tableCount, show 4 ^ biasExponent n B = 2 ^ biasExponent n B * 2 ^ biasExponent n B from mul_pow 2 2 _]
    push_cast
    field_simp
    norm_num
  have mean (U : Fin (tableCount n B) → Table p n) :
      (∑ i, cosine M (U i)) / Fintype.card (Fin (tableCount n B)) = meanCosine M U := by rw [Fintype.card_fin]; rfl
  rw [← enough]
  cases bit
  · have ne : M ≠ 0 := by
      rintro rfl
      simpa [Matrix.mul_apply] using congrFun₂ (secret.1.mul_transpose hG) ⟨0, pos⟩ ⟨0, pos⟩
    have unbiased : (tableFor B I false).ex (cosine M) = 0 := by simp [ex_cosine, tableFor, fourier_unif, ne]
    refine (Law.pr_mono _ ?_).trans (Law.hoeffding_mean_upper _ (tableFor B I false) (cosine M) range margin)
    rintro U ⟨x, near, threshold⟩
    rw [mean, unbiased]
    linarith [threshold.1 rfl, (abs_le.1 near).2]
  · have biased : 1 / 2 ^ biasExponent n B ≤ (tableFor B I true).ex (cosine M) := by
      rw [ex_cosine, tableFor, ite_eq_left rfl, ← one_smul (𝔽 p) M, fourier_noisyTable_smul hG (by omega) small hC secret,
        ← Complex.ofReal_pow, Complex.ofReal_re]
      exact inv_two_pow_le_bias wide small n
    refine (Law.pr_mono _ ?_).trans (Law.hoeffding_mean_lower _ (tableFor B I true) (cosine M) range margin)
    rintro U ⟨x, near, threshold⟩
    rw [mean]
    linarith [not_le.1 (mt threshold.2 (by simp)), (abs_le.1 near).1]

/-- The union bound over the bits of a message. -/
theorem Follows.pr_dec_ne_le {E : Scheme p n B} (h : Follows G B E) (hG : G ≠ .monomial) (wide : 4 ≤ B) (small : 2 * B < p.val)
    (hC : SelfDual I.1) (secret : Solves G I M) (m : List Bool) :
    ((encrypt B (tableCount n B) I m).pr fun c => E.dec M c ≠ some m) ≤ m.length * exp (-n) := by
  rw [encrypt, bitByBit, Law.pr_map]
  refine (Law.pr_mono _ (E' := fun U => ∃ i : Fin m.length, MayDecryptTo B M (U i) (!m[i])) fun U wrong => ?_).trans
    ((Law.pr_exists_le_card_mul_const _ fun i => (Law.pr_pi_apply _ i (MayDecryptTo B M · (!m[i]))).trans_le
      (pr_decrypt_wrongly hG wide small hC secret m[i])).trans_eq (by rw [Fintype.card_fin]))
  obtain ⟨m', output, bits⟩ := h.dec M (List.ofFn U)
  contrapose! wrong
  refine output.trans (congrArg some (List.ext_getElem (by simpa using bits.length_eq.symm) fun i hi' hi => ?_))
  by_contra ne
  exact wrong ⟨i, hi⟩ (by simpa [Bool.eq_not_of_ne ne] using bits.get (i := i) (by simpa) hi')

end EquivalenceEncryption
