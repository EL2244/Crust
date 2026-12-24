import AlekhnovichSize.Keys.AnyKey.Lighter
import AlekhnovichSize.Keys.EverySparse
import AlekhnovichSize.Size.Weights

/-!
# A secure one-bit scheme makes decoding hard (Theorem B.3)

A decoder for random errors of weight `t = ⌈2 √(a n)⌉` can be made to find every error of that weight (`every_sparse_vector`),
and a secure scheme does not allow this (`Secure.findsEveryError_le`). The first step needs a decoder that succeeds with
probability `2^(-O(t))`. That is no restriction, since Prange's algorithm does.
-/

noncomputable section
namespace AlekhnovichSize
open Complexity Cryptography Matrix Real

variable {k r t W : ℕ} {a s α lam : ℝ}

/-- Decoding `t` errors at rate one half has `O(t + lg n)` bits of security. -/
theorem bits_le_weight (hard : BitSecure s (Unpredictable (SD (2 * r) r t))) (pos : 0 < r) :
    s ≤ 6 * t + 5 * logb 2 (2 * r) + 7 := by
  have r0 : (0 : ℝ) < r := mod_cast pos
  have resists := (resistsPrange hard (by omega) (by omega)).mono (s' := s - 5 * logb 2 (2 * r) - 7) (by
    have : logb 2 120 ≤ 7 := by numerical
    rw [logb_mul (x := 120) (by norm_num) (by positivity), logb_pow]
    push_cast
    linarith)
  by_contra! more
  have t0 := t.cast_nonneg (α := ℝ)
  have bound := resists.le_weight_mul_log (two_mul r) (by linarith) (resists.dimension.trans (by push_cast; linarith))
  rw [mul_div_cancel_right₀ _ r0.ne'] at bound
  linarith [bound.trans (mul_le_mul_of_nonneg_left (show logb 2 (1 + 2) ≤ 2 by numerical) t0)]

/-- The parameters of the decoding problem. Its weight is `t ≈ 2 √(a n)`, and it has `1700 t` fewer checks than the sender's
code. -/
structure AnyKeyParameters (a : ℝ) (k r t : ℕ) : Prop where
  one_le : 1 ≤ a
  long : 10 ^ 12 * a ≤ k
  checks : r + 1700 * t = k
  le_weight : 4 * (a * (2 * k)) ≤ t ^ 2
  weight_le : t ^ 2 ≤ 9 * (a * (2 * k))
  light : 10 ^ 5 * t ≤ k

theorem exists_anyKeyParameters (a1 : 1 ≤ a) (long : 10 ^ 12 * a ≤ k) : ∃ r, AnyKeyParameters a k r ⌈2 * √(a * (2 * k))⌉₊ := by
  have one : 1 ≤ a * (2 * k) := by nlinarith
  have square := sq_sqrt (zero_le_one.trans one)
  have root := one_le_sqrt.2 one
  have lower := Nat.le_ceil (2 * √(a * (2 * k)))
  have upper := Nat.ceil_lt_add_one (show 0 ≤ 2 * √(a * (2 * k)) by positivity)
  generalize ⌈2 * √(a * (2 * k))⌉₊ = t at *
  have weight_le : (t : ℝ) ^ 2 ≤ 9 * (a * (2 * k)) := by
    linarith [pow_le_pow_left₀ t.cast_nonneg (show t ≤ 3 * √(a * (2 * k)) by linarith) 2]
  have light : 10 ^ 5 * t ≤ k := by
    have k0 := k.cast_nonneg (α := ℝ)
    exact_mod_cast le_of_pow_le_pow_left₀ two_ne_zero k0
      (show (10 ^ 5 * t : ℝ) ^ 2 ≤ k ^ 2 by linarith [mul_le_mul_of_nonneg_right long k0, sq_nonneg (k : ℝ)])
  exact ⟨k - 1700 * t, a1, long, by omega, by linarith [pow_le_pow_left₀ (by positivity) lower 2], weight_le, light⟩

namespace AnyKeyParameters
variable (P : AnyKeyParameters a k r t)
include P

theorem lg_le : logb 2 (2 * k) ≤ t := by
  have n1 : (1 : ℝ) ≤ 2 * k := by linarith [P.one_le, P.long]
  have : √(2 * k) ≤ t / 2 := (sqrt_le_left (by positivity)).2 (by nlinarith [P.le_weight, P.one_le])
  linarith [logb_two_le_two_mul_log n1, log_le_sqrt (zero_le_one.trans n1)]

theorem seven_le : (7 : ℝ) ≤ t :=
  le_of_pow_le_pow_left₀ two_ne_zero t.cast_nonneg (by nlinarith [P.le_weight, P.one_le, P.long])

theorem shortened : 0 < r ∧ r ≤ k ∧ k ≤ 2 * r ∧ t ≤ r := by
  have : 7 ≤ t := mod_cast P.seven_le
  have := P.checks
  have := P.light
  omega

/-- The positions that are deleted hold no error with probability `e^(-O(a))`. -/
theorem le_errorFree : exp (-(122400 * a)) ≤ (1 - t / (2 * r) : ℝ) ^ (2 * (1700 * t)) := by
  obtain ⟨r0, -, half, light⟩ : (0 : ℝ) < r ∧ (r : ℝ) ≤ k ∧ (k : ℝ) ≤ 2 * r ∧ (t : ℝ) ≤ r := mod_cast P.shortened
  refine le_trans (exp_le_exp.2 (neg_le_neg ?_))
    (exp_neg_two_mul_le_one_sub_pow (by positivity) ((div_le_iff₀ (by positivity)).2 (by linarith)) _)
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  push_cast
  linarith [P.weight_le, mul_le_mul_of_nonneg_left half (zero_le_one.trans P.one_le)]

/-- Lemma B.2 at these parameters. -/
theorem exists_findsEveryError {T : ℕ} {ε : ℝ} {decode : Words r r × Str r → Str (2 * r)} (small : HasCirc decode T) (pos : 0 < ε)
    (solves : ε ≤ (SD (2 * r) r t).pr fun p => decode p.1 = p.2) (often : -(13 * t) ≤ logb 2 ε) :
    ∃ R, HasGates R (60 * ((2 * k) ^ 5 + T)) ∧
      FindsEveryError (k := k) R t (ε * exp (-(122400 * a)) / (2 * (2 * k) ^ 2)) (exp (-a) / 10) := by
  obtain ⟨a1, long, checks, le_weight, -, light⟩ := id P
  have k0 : (0 : ℝ) < k := by linarith
  have lg := P.lg_le
  have t7 := P.seven_le
  obtain ⟨R, gates, finds⟩ := every_sparse_vector small pos solves checks (by omega) (by omega)
    (by
      rw [logb_div (by positivity) pos.ne', logb_mul (by norm_num) (by positivity), logb_pow]
      push_cast
      linarith [show logb 2 8 ≤ 4 by numerical])
    (by
      rw [show (4 * k : ℝ) = 2 * (2 * k) by ring, logb_mul two_ne_zero (by positivity), logb_two_two]
      push_cast
      nlinarith only [lg, t7])
  refine ⟨R, gates, le_trans (Law.pr_mono _ fun H => Exists.imp fun e => And.imp_right fun fails => ?_) (finds.trans ?_)⟩
  · exact fails.trans_le (by gcongr; exact P.le_errorFree)
  have tiny {x : ℝ} (hx : x ≤ -0.06 * k) : 2 ^ x ≤ exp (-a) / 20 :=
    calc _ ≤ exp (-a) / exp 19 := by
          rw [rpow_def_of_pos two_pos, ← exp_sub, exp_le_exp]
          nlinarith only [hx, a1, long, half_lt_log_two]
      _ ≤ _ := by gcongr; linarith [add_one_le_exp 19]
  refine (add_le_add (tiny ?_) (tiny le_rfl)).trans_eq (by ring)
  push_cast
  nlinarith only [le_weight, a1, k0]

end AnyKeyParameters

namespace OneBitScheme.Secure
variable {E : OneBitScheme k} (h : E.Secure W α lam) (P : AnyKeyParameters (E.overlap α) k r t)
include h P

/-- The theorem for decoders that succeed with probability at least `2^(-13 t)`. -/
private theorem decoding_hard_of_le (loss : s ≤ lam - 10 ^ 6 * (E.overlap α + logb 2 (2 * k))) (cap : s ≤ 13 * t) :
    BitSecure s (Unpredictable (SD (2 * r) r t)) := by
  intro T T1 decode small
  by_contra! solves
  have T1 : (1 : ℝ) ≤ T := mod_cast T1
  have k1 : (1 : ℝ) ≤ k := mod_cast h.k_pos
  obtain ⟨R, gates, finds⟩ := P.exists_findsEveryError small (by positivity) solves.le (by
    rw [logb_div (by positivity) (by positivity), logb_two_two_rpow]
    linarith [logb_two_natCast_nonneg T])
  have bound := h.findsEveryError_le finds gates (by positivity) (by linarith [P.le_weight, sq_nonneg (t : ℝ)])
  -- The left side of this bound is more than twice each term on the right, as we see by taking logarithms.
  have a1 := P.one_le
  have n1 : (1 : ℝ) ≤ 2 * k := by linarith
  have ln := log_le_logb_two n1
  have ln0 := log_nonneg n1
  have lnT := log_nonneg T1
  have ln8 : log 8 ≤ 3 := by numerical
  have lg := P.lg_le
  have gates_le : 40000 * ((2 * k) ^ 5 + (60 * ((2 * k) ^ 5 + T) : ℕ)) ≤ exp 16 * ((2 * k) ^ 5 * T) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (show 5000000 ≤ exp 16 by numerical) (by positivity))
    push_cast
    nlinarith only [one_le_pow₀ n1 (n := 5), T1]
  replace bound := bound.trans (add_le_add (div_le_div_of_nonneg_right gates_le (by positivity)) le_rfl)
  generalize (2 * k : ℝ) = n at *
  have twice {x y : ℝ} (x0 : 0 < x) (y0 : 0 < y) (lt : log 2 + log y < log x) : y < x / 2 := by
    rw [← log_mul two_ne_zero y0.ne', log_lt_log_iff (by positivity) x0] at lt
    linarith
  refine bound.not_gt ((add_lt_add (twice (by positivity) (by positivity) ?_) (twice (by positivity) (by positivity) ?_)).trans_eq
    (add_halves _)) <;> simp (disch := positivity) only [log_mul, log_div, log_pow, log_exp, log_rpow, Nat.cast_ofNat]
  · have := mul_le_mul_of_nonneg_left half_lt_log_two.le (show 0 ≤ lam - s by linarith)
    linarith [log_two_lt_one]
  · have : s * log 2 ≤ 13 * t * 1 := mul_le_mul cap log_two_lt_one.le log_two_pos.le (by positivity)
    linarith [log_two_lt_one, P.long, show (10 ^ 5 * t : ℝ) ≤ k from mod_cast P.light]

/-- **Theorem B.3,** with its constants. -/
theorem decoding_hard : BitSecure (lam - 10 ^ 6 * (E.overlap α + logb 2 (2 * k))) (Unpredictable (SD (2 * r) r t)) := by
  refine h.decoding_hard_of_le P le_rfl (not_lt.1 fun more => ?_)
  have prange := bits_le_weight (h.decoding_hard_of_le P more.le le_rfl) P.shortened.1
  have : logb 2 (2 * r) ≤ logb 2 (2 * k) :=
    mod_cast logb_natCast_le_logb_natCast (b := 2) one_le_two (Nat.mul_le_mul_left 2 P.shortened.2.1)
  linarith [P.lg_le, P.seven_le]

end OneBitScheme.Secure

/-- **Theorem B.3.** -/
theorem any_key : AnyKey := by
  refine ⟨10 ^ 11, 1700, 10 ^ 6, fun k W E α lam size α_pos decrypts hides => ?_⟩
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  intro large
  have h : E.Secure W α lam := ⟨size, α_pos, decrypts, hides, large⟩
  obtain ⟨r, P⟩ := exists_anyKeyParameters h.one_le_overlap h.overlap_le_length
  exact ⟨r, P.checks, P.shortened.2.2.2, h.decoding_hard P⟩

end AlekhnovichSize
