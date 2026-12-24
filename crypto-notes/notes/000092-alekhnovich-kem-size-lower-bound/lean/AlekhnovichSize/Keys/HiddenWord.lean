import AlekhnovichSize.Statements
import AlekhnovichSize.Keys.HiddenWord.UsualRule

/-!
# A secure scheme contains a sparse vector (Lemma B.4)

1. The recipient predicts the pad `⟨y, f⟩` for some sum `y` of the key's words, and an eavesdropper does not (`OneWord`).
2. So the sender makes many errors, and its error `f` is hard to find (`HardToFind`).
3. So no efficient predictor beats the usual rule of decryption (`Check`, `UsualRule`), and `y` must hide a sparse word
   `ξ = z B + y`.
4. That word is hard to find too (`HardToFind`).

The bound on finding `f` has an additive term `e^(-Ω(n))`, which the paper absorbs in `2^(-λ)`. It does no harm in Theorem B.3.
-/

noncomputable section
namespace AlekhnovichSize
open Complexity Cryptography Matrix Real

variable {k W : ℕ} {α lam : ℝ}

/-- A hidden word meets the sender's errors in few positions. -/
theorem IsHiddenWord.overlap_le {p a : ℝ} {B : Words k k} {y ξ : Str (2 * k)} (h : IsHiddenWord p (exp (-a)) B y ξ)
    (p1 : p ≤ 1 / 40) : 2 * p * hammingNorm ξ ≤ a := by
  linarith [exp_le_exp.1 (h.2.trans (one_sub_pow_le_exp_neg_mul (by linarith) _))]

namespace OneBitScheme

/-- The number `a = ln (2^ℓ h / α) + 1`, which will bound the average overlap of the two sparse vectors. -/
def overlap (E : OneBitScheme k) (α : ℝ) : ℝ := log (2 ^ E.ℓ * E.h / α) + 1

/-- The hypotheses of Theorem B.3, with the constant `C = 10¹¹`. -/
structure Secure (E : OneBitScheme k) (W : ℕ) (α lam : ℝ) : Prop where
  size : E.HasSize W
  α_pos : 0 < α
  decrypts : α ≤ E.correlation
  hides : BitSecure lam E.Hides
  large : 10 ^ 11 * (logb 2 W + E.overlap α) ≤ lam

theorem correlation_le_one (E : OneBitScheme k) : E.correlation ≤ 1 :=
  E.recipient.ex_le_const fun _ => (unif _).ex_le_const fun _ => (unif _).ex_le_const fun _ => Law.ex_le_const _ fun _ =>
    le_of_abs_le (abs_bitSign _).le

namespace Secure
variable {E : OneBitScheme k} (h : E.Secure W α lam) {v : Str E.ℓ}
include h

theorem h_pos : 0 < E.h := E.h_pos (h.α_pos.trans_le h.decrypts)

theorem le_overlap : E.ℓ / 2 + 1 ≤ E.overlap α := by
  have one : (1 : ℝ) ≤ E.h / α := (one_le_div h.α_pos).2 ((h.decrypts.trans E.correlation_le_one).trans (mod_cast h.h_pos))
  rw [overlap, mul_div_assoc, log_mul (by positivity) (by linarith), log_pow]
  nlinarith [log_nonneg one, half_lt_log_two, E.ℓ.cast_nonneg (α := ℝ)]

theorem one_le_overlap : 1 ≤ E.overlap α := le_trans (le_add_of_nonneg_left (by positivity)) h.le_overlap

/-- **Lemma B.4(i):** `λ ≤ 1.5 t`, where `t = p n` is the sender's average number of errors. -/
theorem many_errors : lam ≤ 1.5 * (E.p * (2 * k)) := by
  have W0 : 0 < W := h.h_pos.trans_le h.size.sender
  have W0' : (0 : ℝ) < W := by exact_mod_cast W0
  have pos : 0 < 1 - E.p := by linarith [E.p_le]
  have seldom := logb_two_le_logb_two (by positivity)
    ((h.hides _ (Nat.mul_pos (by omega) (Nat.pow_pos W0))).pow_le h.size h.h_pos)
  push_cast at seldom
  simp (disch := positivity) only [logb_div, logb_mul, logb_pow, logb_two_two_rpow] at seldom
  have rate : -(1.49 * E.p) ≤ logb 2 (1 - E.p) := by
    have : (1 - E.p)⁻¹ ≤ 1 + 1.03 * E.p := (inv_le_iff_one_le_mul₀ pos).2 (by nlinarith [E.p_nonneg, E.p_le])
    rw [logb, le_div_iff₀ log_two_pos]
    nlinarith [one_sub_inv_le_log_of_pos pos, log_two_gt_d9, E.p_nonneg]
  push_cast at seldom
  linarith [mul_le_mul_of_nonneg_left rate k.cast_nonneg, h.large, h.one_le_overlap, logb_two_natCast_nonneg W,
    logb_two_le_self (x := 3) (by norm_num), logb_two_le_self (x := 6) (by norm_num)]

theorem le_length : 13 * lam ≤ k := by nlinarith [h.many_errors, E.p_le, k.cast_nonneg (α := ℝ)]

theorem overlap_le_length : 10 ^ 12 * E.overlap α ≤ k := by
  linarith [h.le_length, h.large, h.one_le_overlap, logb_two_natCast_nonneg W]

theorem k_pos : 0 < k := by exact_mod_cast show (0 : ℝ) < k by linarith [h.overlap_le_length, h.one_le_overlap]

theorem short : E.ℓ ≤ 2 * k := by
  exact_mod_cast show (E.ℓ : ℝ) ≤ 2 * k by linarith [h.overlap_le_length, h.le_overlap, h.one_le_overlap]

theorem padHidden (carries : v ⬝ᵥ E.c = 1) (T : ℕ) :
    PadHidden E.noise (E.word v) (180 * ((2 * k) ^ 5 + T)) (1086 * ((2 * k) ^ 5 + T) / 2 ^ lam) := by
  have : 0 < (2 * k) ^ 5 := Nat.pow_pos (by have := h.k_pos; omega)
  refine Hides.padHidden (fun guess small => ?_) carries h.short h.k_pos h.h_pos
  exact (h.hides (1086 * ((2 * k) ^ 5 + T)) (by omega) guess (small.mono (by omega))).trans_eq (by push_cast; rfl)

/-- **Lemma B.4(i):** the sender's error is hard to find. -/
theorem error_hard (T : ℕ) :
    Unpredictable (syndromeDecoding k E.noise) T (1086 * ((2 * k) ^ 5 + T) / 2 ^ lam + 2 * exp (-k / 400)) :=
  have ⟨_, carries⟩ := Noise.exists_dotProduct_eq_one E.c_ne_zero
  (h.padHidden carries T).error_hard h.k_pos E.p_nonneg E.p_le

/-- **Lemma B.4(ii):** a word hidden in the key is hard to find. -/
theorem word_hard (carries : v ⬝ᵥ E.c = 1) {T : ℕ} {find : Words k k × Str (2 * k) → Str (2 * k)} (small : HasCirc find T) :
    ((E.word v).ex fun y => (unif _).pr fun B => IsHiddenWord E.p (exp (-E.overlap α)) B (y B) (find (B, y B))) ≤
      1086 * ((2 * k) ^ 5 + T) / 2 ^ lam / exp (-E.overlap α) :=
  (le_div_iff₀' (exp_pos _)).2 ((h.padHidden carries T).word_hard E.p_nonneg E.p_le small)

/-- In particular, the error is hidden from every circuit that is polynomial in a number `M` with `lg M ≪ λ`. -/
theorem error_hard_poly {M : ℕ} (length : 2 * k ≤ M) (large : 1000 ≤ M) (small : 10 ^ 5 * logb 2 M ≤ lam) :
    Unpredictable (syndromeDecoding k E.noise) (M ^ 345) (1 / M ^ 365) := by
  have M1 : (1000 : ℝ) ≤ M := by exact_mod_cast large
  have M0 : (0 : ℝ) < M := by linarith
  have lg := log_le_logb_two (x := M) (by linarith)
  have lg0 := logb_two_natCast_nonneg M
  have gates : (2 * k : ℝ) ^ 5 ≤ M ^ 345 :=
    (pow_le_pow_left₀ (by positivity) (mod_cast length) 5).trans (pow_le_pow_right₀ (by linarith) (by omega))
  have secure : (M : ℝ) ^ 712 ≤ 2 ^ lam := le_rpow_of_logb_le one_lt_two (by rw [logb_pow]; push_cast; linarith)
  have long : exp (-k / 400) ≤ 1 / M ^ 367 := by
    rw [← le_log_iff_exp_le (by positivity), one_div, log_inv, log_pow]
    push_cast
    linarith [h.le_length]
  refine (h.error_hard _).mono le_rfl ?_
  push_cast
  calc _ ≤ (1086 * (M ^ 345 + M ^ 345) / M ^ 712 + 2 * (1 / M ^ 367) : ℝ) := by gcongr
    _ = (2174 / M ^ 2 / M ^ 365 : ℝ) := by field_simp; norm_num
    _ ≤ _ := div_le_div_of_nonneg_right ((div_le_one (by positivity)).2 (by nlinarith only [M1])) (by positivity)

/-- **Lemma B.4(ii):** with probability `e^(-a)`, a sum of the key's words that carries the message hides a sparse word. -/
theorem exists_hidden_word : ∃ v, v ⬝ᵥ E.c = 1 ∧
    exp (-E.overlap α) ≤ (E.word v).ex fun y => (unif _).pr fun B => ∃ ξ, IsHiddenWord E.p (exp (-E.overlap α)) B (y B) ξ := by
  obtain ⟨v, ρ, carries, word, gates, predicts⟩ := E.exists_predictor h.size h.short h.k_pos h.α_pos h.decrypts
  have a1 := h.one_le_overlap
  have W1 : (1 : ℝ) ≤ W := by exact_mod_cast h.h_pos.trans_le h.size.sender
  have lgW := logb_two_natCast_nonneg W
  -- One number `M = (W eᵃ)^O(1)` bounds the circuits and the inverse of the precision.
  obtain ⟨M, size, precise, lgM⟩ : ∃ M : ℕ, 1000 * W ^ 6 ≤ M ∧ 1000 * exp (E.overlap α) ≤ M ∧ 10 ^ 5 * logb 2 M ≤ lam := by
    have e1 := one_le_exp (zero_le_one.trans a1)
    have lower := Nat.le_ceil (exp (E.overlap α))
    have upper : ⌈exp (E.overlap α)⌉₊ ≤ 2 * exp (E.overlap α) := by linarith [Nat.ceil_lt_add_one (exp_pos (E.overlap α)).le]
    generalize ⌈exp (E.overlap α)⌉₊ = m at lower upper
    have m0 : (0 : ℝ) < m := by linarith
    refine ⟨1000 * W ^ 6 * m, Nat.le_mul_of_pos_right _ (mod_cast m0), ?_, ?_⟩ <;> push_cast
    · nlinarith [one_le_pow₀ W1 (n := 6)]
    have lg := logb_two_le_logb_two m0 upper
    simp (disch := positivity) only [logb_mul, logb_pow, logb_two_two, Nat.cast_ofNat] at lg ⊢
    linarith [h.large, logb_two_le_self (x := 1000) (by norm_num), logb_two_le_two_mul_log e1, log_exp (E.overlap α)]
  have W6 : W ≤ W ^ 6 := Nat.le_self_pow (by omega) _
  have length := h.size.length
  have pos := h.k_pos
  have errors : 10 * log M ≤ E.p * k := by
    linarith [h.many_errors, log_le_logb_two (x := M) (mod_cast show 1 ≤ M by omega), logb_two_natCast_nonneg M]
  have only := ρ.ex_mono_support fun C hC => HiddenWord.padCorrelation_le_pr_hidden (h.error_hard_poly (by omega) (by omega) lgM)
    E.p_nonneg E.p_le errors pos (by omega) (by omega) (exp_pos (-E.overlap α)).le ((gates C hC).1.mono (by omega))
    ((gates C hC).2.mono (by omega))
  rw [Law.ex_add, Law.ex_const] at only
  have correlation : α / (2 ^ E.ℓ * E.h) = exp 1 * exp (-E.overlap α) := by
    have := h.α_pos
    have : (0 : ℝ) < E.h := mod_cast h.h_pos
    rw [← exp_add, overlap, neg_add, add_neg_cancel_comm_assoc, Real.exp_neg, exp_log (by positivity), inv_div]
  have error : 6 / M ≤ 0.006 * exp (-E.overlap α) :=
    (div_le_div_of_nonneg_left (by norm_num) (by positivity) precise).trans_eq (by rw [Real.exp_neg]; field_simp; norm_num)
  refine ⟨v, carries, ?_⟩
  rw [← word, Law.ex_map]
  linarith [mul_le_mul_of_nonneg_right exp_one_gt_d9.le (exp_pos (-E.overlap α)).le, exp_pos (-E.overlap α)]

end Secure
end OneBitScheme

/-- **The key of a secure scheme hides a sparse vector.** -/
theorem key_hides_sparse_vector : KeyHidesSparseVector := by
  refine ⟨10 ^ 11, fun k W E α lam size α_pos decrypts hides => ?_⟩
  intro a large
  rw [Nat.cast_pow, Nat.cast_ofNat] at large
  have h : E.Secure W α lam := ⟨size, α_pos, decrypts, hides, large⟩
  obtain ⟨v, carries, often⟩ := h.exists_hidden_word
  rw [OneBitScheme.word, Law.ex_map] at often
  refine ⟨v, carries, often.trans (E.recipient.ex_mono fun C => (unif _).pr_mono fun B ⟨ξ, hidden⟩ => ?_)⟩
  have overlap : 2 * E.p * hammingNorm ξ ≤ a := hidden.overlap_le E.p_le
  have a1 : 1 ≤ a := h.one_le_overlap
  obtain ⟨z, hz⟩ := hidden.1
  refine ⟨z, ξ, by rw [← hz, add_add_cancel_left], ?_, hidden.2⟩
  nlinarith [mul_le_mul_of_nonneg_right h.many_errors (hammingNorm ξ).cast_nonneg, k.cast_nonneg (α := ℝ)]

end AlekhnovichSize
