import NumberPartitioning.Scheme.Noise
import Shared.Probability.Concentration.Hoeffding
import Shared.LinearAlgebra.Estimates

/-!
# The scheme decrypts correctly

A score is the real part of a character, so its mean is a product over the `w` entries that the sender chose. It comes to `γ`
for the bit 0 and to `-γ` for the bit 1. Hoeffding's bound does the rest.
-/

noncomputable section
namespace NumberPartitioning.Parameters
open Complexity Cryptography Real
open ZMod (stdAddChar)
variable (P : Parameters) {q : ℕ} [NeZero q]

/-! ## One copy -/

/-- The character `(u, v) ↦ e(v / p - s u / q)`. -/
def phase (s : ZMod q) : AddChar (P.Pair q) ℂ where
  toFun c := stdAddChar c.2 * stdAddChar (-(s * c.1))
  map_zero_eq_one' := by simp
  map_add_eq_mul' c d := by
    simp only [Prod.fst_add, Prod.snd_add, mul_add, neg_add, AddChar.map_add_eq_mul]
    ring

theorem phase_apply (s : ZMod q) (c : P.Pair q) : P.phase s c = stdAddChar c.2 * stdAddChar (-(s * c.1)) := rfl

theorem score_eq (s : ZMod q) (c : P.Pair q) : P.score s c = (P.phase s c).re := by
  have := fourierChar_mul_sub_position 1 (position c.2) (s * c.1)
  simp only [Int.cast_one, one_mul, fourierChar_position] at this
  rw [score, ← re_fourierChar, this, phase_apply]

/-- The noise in one entry leaves the bias `c_1`. -/
theorem cex_entry (s : ZMod q) : (P.entry s).cex (P.phase s) = (cos (π / (2 * P.k + 2)) : ℝ) := by
  rw [entry_eq, Law.cex_bind, ← Law.cex_const (unif (ZMod q)) (cos _ : ℝ)]
  refine Law.cex_congr _ fun a => ?_
  have noise := P.cex_noise (h := 1) (by have := P.k_pos; rw [Finset.mem_Icc]; omega) (position (s * a))
  simp only [Int.cast_one, one_mul, fourierChar_position, correlation_one] at noise
  simp only [Law.cex_map, phase_apply]
  rw [Law.cex_mul_const, noise, mul_assoc, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one, mul_one]

/-- Going halfway round the circle changes the sign. -/
theorem phase_shift (s : ZMod q) (β : F2) : P.phase s (0, ((β.val * (P.p / 2) : ℕ) : ZMod P.p)) = (-1) ^ β.val := by
  have half : stdAddChar ((P.p / 2 : ℕ) : ZMod P.p) = -1 := by
    have : (P.k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 P.k_pos.ne'
    rw [show P.p / 2 = 4 * P.k by rw [p]; omega, ← Int.cast_natCast, ZMod.stdAddChar_coe, ← Complex.exp_pi_mul_I, p]
    exact congrArg _ (by push_cast; field_simp; ring)
  rw [phase_apply, Nat.cast_mul, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow, half, mul_zero, neg_zero,
    AddChar.map_zero_eq_one, mul_one]

/-- The distribution of the score of one copy. -/
def scores (q : ℕ) [NeZero q] (β : F2) : Law ℝ := (P.keyGen q).bind fun k => (P.encrypt k.1 β).map (P.score k.2)

/-- A score has mean `(-1) ^ β γ`. -/
theorem mean_score (β : F2) : ((P.scores q β).ex fun x => x) = (-1) ^ β.val * P.γ := by
  have given (s : ZMod q) (choice : Fin P.w → Fin P.m) :
      (((P.entry s).iid P.Index).cex fun key => P.phase s (P.ciphertext key β choice)) = ((-1) ^ β.val * P.γ : ℝ) := by
    have independent := Law.cex_pi_prod (fun _ : Fin P.w => P.entry s) fun _ => P.phase s
    rw [← Law.pi_map_comp (fun _ : P.Index => P.entry s) (e := fun j => (j, choice j)) fun _ _ h => congrArg Prod.fst h,
      Law.cex_map] at independent
    simp only [ciphertext, AddChar.map_add_eq_mul, AddChar.map_sum_eq_prod, phase_shift, Law.cex_mul_const]
    rw [independent, cex_entry, Finset.prod_const, Finset.card_univ, Fintype.card_fin, γ, bias, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one, mul_comm]
  simp only [scores, keyGen_eq, encrypt_eq, Law.ex_bind, Law.ex_map, ex_law, score_eq]
  rw [← Law.ex_const (unif (ZMod q)) (_ * P.γ)]
  refine Law.ex_congr _ fun s => ?_
  rw [Law.ex_comm, ← Law.ex_const (unif (Fin P.w → Fin P.m)) (_ * P.γ)]
  exact Law.ex_congr _ fun choice => congrArg Complex.re (given s choice)

/-! ## The sum of the scores -/

/-- What the receiver holds: the secret key and an encryption of `β`. -/
def received (E : P.Scheme) (β : F2) : Law (P.SecretKey × P.Ciphertext) :=
  E.gen.bind fun k => (E.enc k.1 β).map (Prod.mk k.2)

/-- Given the prime, the total is a sum of `R` independent scores. -/
theorem law_totalScore (β : F2) : ((P.received P.scheme β).map fun v => P.totalScore v.1 v.2) =
    (unif (Modulus P.m)).bind fun q => ((P.scores q β).iid (Fin P.R)).map fun x => ∑ r, x r := by
  simp only [received, gen_eq, Law.bind_bind, Law.bind_map, Law.map_bind]
  refine Law.bind_congr _ fun q => ?_
  simp only [scores, Law.iid, Law.pi_bind, Law.pi_map, Law.bind_map, Law.map_map, P.enc_eq q.lt, P.totalScore_eq q.lt]

/-- The total almost always has the right sign, with a margin. -/
theorem pr_small_total (β : F2) {ε : ℝ} (nonneg : 0 ≤ ε) (le_one : ε ≤ 1) :
    ((P.received P.scheme β).pr fun v => (-1) ^ β.val * P.totalScore v.1 v.2 ≤ ε) ≤ exp (ε - P.m) := by
  have R : (0 : ℝ) < P.R := by exact_mod_cast P.R_pos
  have m : (2 : ℝ) ≤ P.m := by exact_mod_cast P.two_le_m
  have enough : 2 * P.m ≤ P.R * P.γ ^ 2 := (div_le_iff₀ (pow_pos P.γ_pos 2)).1 P.R_large
  obtain ⟨δ, rfl⟩ : ∃ δ, ε = δ * P.R := ⟨ε / P.R, (div_mul_cancel₀ _ R.ne').symm⟩
  have gap : δ ≤ P.γ := le_of_mul_le_mul_right
    (by linarith [mul_le_mul_of_nonneg_left P.γ_le_one (mul_pos R P.γ_pos).le]) R
  rw [← Law.pr_map _ (fun v : P.SecretKey × P.Ciphertext => P.totalScore v.1 v.2) fun x => (-1) ^ β.val * x ≤ δ * P.R,
    law_totalScore, Law.pr_bind]
  refine Law.ex_le_const _ fun q => ?_
  have bounded : ∀ x ∈ (P.scores q β).support, -1 ≤ (-1) ^ β.val * x ∧ (-1) ^ β.val * x ≤ 1 := by
    simp only [scores, Law.mem_support_bind, Law.mem_support_map]
    rintro _ ⟨k, -, c, -, rfl⟩
    rw [← abs_le, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact abs_cos_le_one _
  have hoeffding := Law.hoeffding_lower (fun _ : Fin P.R => P.scores q β) Finset.univ (fun _ x => (-1) ^ β.val * x)
    (fun _ _ => bounded) (mul_nonneg R.le (sub_nonneg.2 gap))
  have mean : ((P.scores q β).ex fun x => (-1) ^ β.val * x) = P.γ := by
    rw [Law.ex_const_mul, mean_score, ← mul_assoc, ← mul_pow]; simp
  simp only [mean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at hoeffding
  rw [Law.pr_map]
  refine (Law.pr_mono _ fun x hx => by linarith).trans (hoeffding.trans (exp_le_exp.2 ?_))
  rw [show 2 * (P.R * (P.γ - δ)) ^ 2 / (P.R * (1 - -1) ^ 2) = P.R * (P.γ - δ) ^ 2 / 2 by field_simp; ring]
  linarith [mul_le_mul_of_nonneg_left P.γ_le_one nonneg, mul_nonneg R.le (sq_nonneg δ)]

/-- A scheme errs only on a small or wrong total, if it decrypts like ours whenever the total is clear. -/
theorem error_le (E : P.Scheme) (β : F2) {ε : ℝ} (nonneg : 0 ≤ ε)
    (agrees : ∀ sk c, ε < |P.totalScore sk c| → E.dec sk c = P.scheme.dec sk c) :
    (E.gen.ex fun k => E.error k β) ≤ (P.received E β).pr fun v => (-1) ^ β.val * P.totalScore v.1 v.2 ≤ ε := by
  refine Law.ex_mono _ fun k => Law.pr_mono (E.enc k.1 β) fun c wrong => le_of_not_gt fun clear => wrong ?_
  obtain rfl | rfl : β = 0 ∨ β = 1 := (by decide : ∀ β : F2, β = 0 ∨ β = 1) β
  · rw [show (0 : F2).val = 0 from rfl, pow_zero, one_mul] at clear
    exact (agrees _ _ (clear.trans_le (le_abs_self _))).trans (congrArg some (ite_eq_left (nonneg.trans_lt clear)))
  · rw [show (1 : F2).val = 1 from rfl, pow_one, neg_one_mul] at clear
    exact (agrees _ _ (clear.trans_le (neg_le_abs _))).trans (congrArg some (ite_eq_right (by linarith)))

/-- The scheme errs with probability at most `e ^ (-m)`. -/
theorem scheme_correct : P.scheme.Correct (exp (-P.m)) := fun β =>
  (P.error_le _ β le_rfl fun _ _ _ => rfl).trans (by simpa using P.pr_small_total β le_rfl zero_le_one)

/-- Rounding adds at most `4 ^ (-m)` to the error. -/
theorem IsRounding.correct {P : Parameters} {E : P.Scheme} (h : P.IsRounding E) : E.Correct (exp (-P.m) + 1 / 4 ^ P.m) := by
  intro β
  have nonneg : (0 : ℝ) ≤ 1 / 8 ^ P.m := by positivity
  have le_one : (1 : ℝ) / 8 ^ P.m ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
  have small : 4 * (1 / 8 ^ P.m) ≤ (1 : ℝ) / 4 ^ P.m := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, show (8 : ℝ) = 2 * 4 by norm_num, mul_pow]
    exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) (pow_le_pow_right₀ one_le_two P.two_le_m)) (by positivity)
  have close : Close _ (P.received E β) (P.received P.scheme β) := h.gen.bind_bind fun k => (h.enc k.1 β).map _
  have total := (P.error_le E β nonneg h.dec).trans (close.pr_le _)
  have ideal := P.pr_small_total β nonneg le_one
  generalize (1 : ℝ) / 8 ^ P.m = ε at *
  have growth : exp ε ≤ 1 + 2 * ε := exp_le_one_add_two_mul nonneg le_one
  have tiny : exp (-P.m) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 (Nat.cast_nonneg _))
  rw [sub_eq_add_neg, exp_add] at ideal
  linarith [mul_le_mul_of_nonneg_right growth (exp_pos (-P.m)).le, mul_le_mul_of_nonneg_left tiny nonneg]

end NumberPartitioning.Parameters
