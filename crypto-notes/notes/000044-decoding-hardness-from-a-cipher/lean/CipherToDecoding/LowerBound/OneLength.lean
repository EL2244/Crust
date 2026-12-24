import CipherToDecoding.LowerBound.Fit
import CipherToDecoding.LowerBound.LastStep
import CipherToDecoding.LowerBound.Rounds
import Shared.LinearAlgebra.Numerical
import Shared.Probability.Birthday

/-!
# The lower bound at one block length

The argument of Theorem 17.2, with constants of our own. Among `2 ^ Q` plaintexts every set has order at most `Q`, and
among `2 ^ Q` random ciphertexts every set has a much lower order once the last step is undone. Each round halves the
order. So every inner bit is too far from one of the two ends: seen from there, all its sums are nearly unbiased, and it
fits no linear model that was chosen at that end.
-/

noncomputable section
namespace CipherToDecoding.LowerBound
open Complexity Function

variable {E : Cipher} {Q H c e j k : ℕ}

/-- Our form of the hypotheses of Theorem 17.2, for `2 ^ Q` texts. Here `2 ^ (c + e)` is the power of two just above
`Q`. The last step brings the order down to `2 ^ c`, by means of `2 H` places with patterns of about `2 ^ e` bits. -/
structure Parameters (E : Cipher) (Q H c e : ℕ) : Prop where
  low : Q < 2 ^ (c + e)
  high : 2 ^ (c + e) ≤ 2 * Q
  /-- The order falls to one within `c + e` rounds from the plaintexts, and within `c` from the ciphertexts. -/
  rounds : c + e + c + 2 ≤ E.rounds
  rounds_le : E.rounds ≤ E.n
  places : Q < H
  /-- The places fit into half of the block. -/
  fits : 4 * (2 * H * (2 ^ e + 18 + 1)) ≤ E.n

theorem Parameters.places_le (p : Parameters E Q H c e) : 8 * H ≤ E.n := by
  have := Nat.le_mul_of_pos_right (m := 2 ^ e + 18 + 1) (2 * H) (Nat.succ_pos _)
  have := p.fits
  omega

/-! ## The errors -/

/-- A bound on each of the errors, for `2 ^ Q` texts and `2 H` places. -/
def decay (Q H : ℕ) : ℝ := 2 ^ (2 * Q) * Real.exp (-(H / 2 ^ 21))

/-- The sum of the errors, the paper's `2 ^ (-σ)`. It bounds both the bias and the fraction of exceptional lists. -/
def error (n Q H : ℕ) : ℝ := (5 * n + 9) * decay Q H

theorem decay_pos : 0 < decay Q H := mul_pos (pow_pos two_pos _) (Real.exp_pos _)

theorem le_decay (x : ℝ) (nonneg : 0 ≤ x) (small : x ≤ 1 - 1 / 2 ^ 21) (hj : j ≤ 2 * Q) (hk : H ≤ k) :
    2 ^ j * x ^ k ≤ decay Q H := by
  refine mul_le_mul (pow_le_pow_right₀ one_le_two hj) ?_ (pow_nonneg nonneg k) (by positivity)
  have base : x ≤ Real.exp (-(1 / 2 ^ 21)) := by linarith [Real.add_one_le_exp (-(1 / 2 ^ 21))]
  refine (pow_le_pow_of_le_one nonneg (by linarith) hk).trans ((pow_le_pow_left₀ nonneg base H).trans_eq ?_)
  rw [← Real.exp_nat_mul, mul_neg, mul_one_div]

theorem div_le_decay (j k : ℕ) (hj : j ≤ 2 * Q) (hk : H ≤ k) : 2 ^ j / 2 ^ k ≤ decay Q H := by
  simpa only [one_div_pow, mul_one_div] using le_decay (1 / 2) (by norm_num) (by norm_num) hj hk

theorem decay_le_error (n : ℕ) : decay Q H ≤ error n Q H :=
  le_mul_of_one_le_left decay_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n])

theorem Parameters.roundsBias_le (p : Parameters E Q H c e) {a : ℕ} (ha : 2 ^ a ≤ 2 * Q) :
    roundsBias E a ≤ 8 * decay Q H + E.n * (4 * decay Q H) := by
  have := p.places_le
  have last := div_le_decay (Q := Q) (H := H) 0 E.n (by omega) (by omega)
  have each := le_decay (7 / 8) (by norm_num) (by norm_num) ha (by omega : H ≤ E.n / 3)
  rw [pow_zero] at last
  rw [roundsBias, div_eq_mul_one_div 8]
  exact add_le_add (by linarith)
    (mul_le_mul (Nat.cast_le.2 p.rounds_le) (by linarith) (by positivity) (Nat.cast_nonneg _))

/-! ## An inner bit is unbiased at one end -/

/-- **The first half of Theorem 17.2, for a late bit.** It is unbiased on nearly every list of plaintexts. -/
theorem Parameters.unbiased_on_plaintexts (p : Parameters E Q H c e) (b : E.InnerBit) (late : c + e < b.round) :
    ((unif (Fin (2 ^ Q) → Block E.n)).pr fun P =>
      ¬Unbiased (law fun ω : E.Instance => b.value ω ∘ P) (error E.n Q H)) ≤ error E.n Q H := by
  refine le_trans (Law.pr_mono _ fun P => mt fun distinct w nonzero even => ?_) (pr_not_injective.trans ?_)
  · have bias := abs_bias_forwards b late distinct
      ((Fintype.card_fin _).trans_lt (Nat.pow_lt_pow_right one_lt_two p.low)) nonzero even
    have pos : 0 < decay Q H := decay_pos
    rw [error]
    linarith [p.roundsBias_le p.high, mul_nonneg (Nat.cast_nonneg E.n) pos.le]
  · have := p.places_le
    simp only [Fintype.card_fin, Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
    exact (div_le_decay (Q * 2) E.n (by omega) (by omega)).trans (decay_le_error _)

/-- **The first half of Theorem 17.2, for an early bit.** It is unbiased on nearly every list of ciphertexts. -/
theorem Parameters.unbiased_on_ciphertexts (p : Parameters E Q H c e) (b : E.InnerBit) (early : b.round ≤ c + e) :
    ((unif (Fin (2 ^ Q) → Block E.n)).pr fun C =>
      ¬Unbiased (law fun ω : E.Instance => b.value ω ∘ E.decrypt ω ∘ C) (error E.n Q H)) ≤ error E.n Q H := by
  have ⟨low, high, rounds, _, places, fits⟩ := p
  have order : 2 ^ c ≤ 2 * Q := (Nat.pow_le_pow_right two_pos (Nat.le_add_right c e)).trans high
  refine le_trans (Law.pr_mono _ fun C => mt fun varied w nonzero even => ?_) ((pr_not_varied_patterns fits
    ((Fintype.card_fin _).trans_le (Nat.pow_le_pow_right two_pos places.le))).trans ?_)
  · have last := Varied.pr_order E.odd varied (r := 2 ^ e) (d := 2 ^ c) (by omega) le_rfl fits
      (by rw [Fintype.card_fin, ← pow_mul, ← pow_add, add_comm]; exact Nat.pow_le_pow_right two_pos low.le) nonzero
    rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, mul_left_comm, mul_one_div] at last
    have not_isolated := le_decay (1 - 1 / 2 ^ 20 / 2) (by norm_num) (by norm_num) order (le_refl H)
    have long_chain := div_le_decay (Q := Q) (H := H) Q (H + 1) (by omega) (by omega)
    rw [error]
    linarith [abs_bias_backwards (a := c) b (by omega) C even, p.roundsBias_le order,
      mul_le_mul_of_nonneg_left long_chain (Nat.cast_nonneg (α := ℝ) E.n)]
  · have four : Real.exp 1 ≤ 2 ^ 2 := by linarith [Real.exp_one_lt_three]
    have Q_pos : 0 < 2 * Q := (Nat.two_pow_pos c).trans_le order
    exact (div_le_div_of_nonneg_right four (pow_nonneg zero_le_two H)).trans
      ((div_le_decay 2 H (by omega) le_rfl).trans (decay_le_error _))

/-! ## Lists of models -/

/-- If the bits are unbiased for most lists of texts, then no model of a short list, chosen from the texts, is likely
to fit. -/
theorem pr_some_model_fits {Ω T : Type} [Finite Ω] [Nonempty Ω] [Finite T] [Nonempty T] {q B n : ℕ} {x ε : ℝ}
    {f : Ω → T → Fin q → F2} (rare : ((unif T).pr fun t => ¬Unbiased (law fun ω => f ω t) ε) ≤ ε)
    {models : T → List (LinearModel q)} (pos : 0 < n) (tiny : 2 ^ 1 / 2 ^ n ≤ ε)
    (short : ∀ t, (models t).length ≤ B ∧ ∀ M ∈ models t, n ≤ M.N ∧ M.η * M.N ≤ x) :
    ((unif Ω).ex fun ω => (unif T).pr fun t => ∃ M ∈ models t, M.Fits (f ω t)) ≤
      B * (Real.exp (8 * x) * (2 * ε)) + ε := by
  have hε : 0 ≤ ε := (Law.pr_nonneg _ _).trans rare
  have nonneg : 0 ≤ Real.exp (8 * x) * (2 * ε) := mul_nonneg (Real.exp_pos _).le (by linarith)
  rw [← Law.pr_prod _ _ fun p : Ω × T => ∃ M ∈ models p.2, M.Fits (f p.1 p.2), Law.pr_prod']
  refine (Law.ex_le_add_pr _ (mul_nonneg (Nat.cast_nonneg B) nonneg) (fun _ => Law.pr_le_one _ _)
    fun t unbiased => ?_).trans (add_le_add le_rfl rare)
  simp only [List.exists_mem_iff_get]
  refine (Law.pr_exists_le_card_mul_const _ fun i => ?_).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((Fintype.card_fin _).trans_le (short t).1)) nonneg)
  obtain ⟨large, errors⟩ := (short t).2 _ (List.get_mem _ i)
  have small := div_le_div_of_nonneg_left (zero_le_two (α := ℝ)) (pow_pos two_pos n)
    (pow_le_pow_right₀ one_le_two large)
  rw [pow_one] at tiny
  exact ((not_not.1 unbiased).pr_fits_le hε _ (pos.trans_le large)).trans <|
    mul_le_mul (Real.exp_le_exp.2 (by linarith)) (by linarith) (add_nonneg (by positivity) hε) (Real.exp_pos _).le

/-- Corollary 17.3 at one block length: use the list of models from the end at which the bit is unbiased. -/
theorem Parameters.pr_both_fit (p : Parameters E Q H c e) (b : E.InnerBit) {B : ℕ} {x : ℝ}
    {fromPlain fromCipher : (Fin (2 ^ Q) → Block E.n) → List (LinearModel (2 ^ Q))}
    (plain : ∀ P, (fromPlain P).length ≤ B ∧ ∀ M ∈ fromPlain P, E.n ≤ M.N ∧ M.η * M.N ≤ x)
    (cipher : ∀ C, (fromCipher C).length ≤ B ∧ ∀ M ∈ fromCipher C, E.n ≤ M.N ∧ M.η * M.N ≤ x) :
    ((unif (E.Instance × (Fin (2 ^ Q) → Block E.n))).pr fun v => (∃ M ∈ fromPlain v.2, M.Fits (b.value v.1 ∘ v.2)) ∧
      ∃ M ∈ fromCipher (E.encrypt v.1 ∘ v.2), M.Fits (b.value v.1 ∘ v.2)) ≤
      B * (Real.exp (8 * x) * (2 * error E.n Q H)) + error E.n Q H := by
  have := p.places_le
  have := (Nat.two_pow_pos _).trans_le p.high
  have tiny := (div_le_decay (Q := Q) (H := H) 1 E.n (by omega) (by omega)).trans (decay_le_error E.n)
  rw [pr_unif_prod]
  rcases Nat.lt_or_ge (c + e) b.round with late | early
  · refine le_trans ?_ (pr_some_model_fits (f := fun ω P => b.value ω ∘ P) (p.unbiased_on_plaintexts b late)
      (NeZero.pos E.n) tiny plain)
    exact Law.ex_mono _ fun ω => Law.pr_mono _ fun _ both => both.1
  · refine le_trans ?_ (pr_some_model_fits (f := fun ω C => b.value ω ∘ E.decrypt ω ∘ C)
      (p.unbiased_on_ciphertexts b early) (NeZero.pos E.n) tiny cipher)
    refine Law.ex_mono _ fun ω => ?_
    have uniform := law_pi_unif fun _ : Fin (2 ^ Q) => law_bijective (E.encrypt_bijective ω)
    refine le_trans ?_ (pr_unif_comp uniform _).le
    exact Law.pr_mono _ fun P both => by simpa only [comp_def, Cipher.decrypt_encrypt] using both.2

end CipherToDecoding.LowerBound
