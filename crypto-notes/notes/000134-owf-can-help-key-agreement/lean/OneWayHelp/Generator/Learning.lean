import OneWayHelp.Generator.Forecasts
import Shared.Probability.Concentration.Hoeffding

/-!
# Learning to predict bits from a test that tells them from random ones

This is the step at which the uniform proof differs from the proof for circuits. A *column* consists of independent
bits, each with some side information. A test accepts the true bits more often than any bits of which many are fresh. A
circuit could be given samples in which the unpredictable bits have been replaced by fresh ones. A machine cannot make
such samples, since it does not know which bits are unpredictable.

So the machine keeps a forecaster, and simulates the bits from its forecasts. As long as the test tells the simulated
bits from the true ones, the hybrid argument points in a direction that lowers the forecaster's square error. If the
simulation has too few fresh bits to be tested, then the forecaster is either accurate or overconfident, and it is made
more modest. One random sample gives the direction on average, so nothing has to be estimated: this is stochastic
gradient descent. The error cannot fall for ever, and so in some round the forecaster is noticeably often accurate.
-/

noncomputable section
namespace OneWayHelp.Generator
open Complexity Finset Function

/-- A column of `t` independent bits, and a test for it with coins in `Ω`. -/
structure Column (I W V Ω : Type) (t : ℕ) where
  /-- The side information and the bit at the place `p`, as a function of uniform coins. -/
  view : I → W → V × F2
  test : Ω → (I → V × F2) → Bool
  rank : I ≃ Fin t
  /-- The number of fresh bits that the test needs in order to notice them. -/
  needed : ℕ

/-- What is kept of one round: the test's coins, a true column, the same column with simulated bits, and whether too few
of these were fresh. -/
abbrev Lesson (I V Ω : Type) : Type := Ω × (I → V × F2) × (I → V × F2) × Bool

/-- The nearest number between `-M` and `M`. -/
def clip (M : ℕ) (k : ℤ) : ℤ := max (-M) (min M k)

theorem natAbs_clip_le (M : ℕ) (k : ℤ) : (clip M k).natAbs ≤ M := by unfold clip; omega

theorem clip_sub_sq_le (M : ℕ) (k : ℤ) (b : F2) : ((clip M k : ℝ) - M * sign b) ^ 2 ≤ ((k : ℝ) - M * sign b) ^ 2 := by
  have : (clip M k - M * sign b).natAbs ≤ (k - M * sign b).natAbs := by
    unfold clip
    obtain e | e := sign_cases b <;> rw [e] <;> omega
  exact_mod_cast Int.natAbs_le_iff_sq_le.1 this

namespace Column
variable {I W V Ω : Type} {t : ℕ} [Fintype I] [DecidableEq I] (C : Column I W V Ω t) (M : ℕ)

/-! ## The algorithm -/

/-- The place `p`, with its bit simulated from the forecaster `z`. -/
def fake (z : I → V → ℤ) (p : I) (s : (W × Fin M) × F2) : V × F2 :=
  ((C.view p s.1.1).1, simulate (z p (C.view p s.1.1).1) s.1.2 s.2)

/-- Too few of the simulated bits are fresh. -/
abbrev Scarce (z : I → V → ℤ) (s : I → W × Fin M) : Prop :=
  #{p | (z p (C.view p (s p).1).1).natAbs ≤ (s p).2.val} < C.needed

def lesson (z : I → V → ℤ) (c : Ω × (I → (W × Fin M) × F2)) : Lesson I V Ω :=
  (c.1, fun p => C.view p (c.2 p).1.1, fun p => C.fake M z p (c.2 p), decide (C.Scarce M z fun p => (c.2 p).1))

/-- The verdict of the test when `v` is put at the place `p`, after true places and before simulated ones. -/
def probe (l : Lesson I V Ω) (p : I) (v : V × F2) : ℤ :=
  (C.test l.1 (update (splice C.rank (C.rank p) l.2.1 l.2.2.1) p v)).toInt

/-- How a lesson moves the forecast `k` for the side information `y`. -/
def nudge (l : Lesson I V Ω) (p : I) (y : V) (k : ℤ) : ℤ :=
  C.probe l p (y, 1) - C.probe l p (y, 0) - 2 * l.2.2.2.toInt * sign (guess k)

/-- The forecaster that results from some lessons. -/
def forecast (ls : List (Lesson I V Ω)) (p : I) (y : V) : ℤ := ls.foldl (fun k l => clip M (k + C.nudge l p y k)) 0

variable [Finite W] [Nonempty W]

/-- The expected number of right guesses, less that of wrong ones. -/
def score (z : I → V → ℤ) : ℝ := ∑ p, (unif W).ex fun w => sign (guess (z p (C.view p w).1)) * sign (C.view p w).2

/-- The score that the forecaster expects of itself. -/
def confidence (z : I → V → ℤ) : ℝ := ∑ p, (unif W).ex fun w => (z p (C.view p w).1).natAbs / M

/-- The square error of the forecaster. -/
def error (z : I → V → ℤ) : ℝ := ∑ p, (unif W).ex fun w => ((z p (C.view p w).1 : ℝ) - M * sign (C.view p w).2) ^ 2

variable [Finite Ω] [Nonempty Ω] [NeZero M]

/-- The lessons of the first `k` rounds. -/
def train : ℕ → Law (List (Lesson I V Ω))
  | 0 => .pure []
  | k + 1 => (train k).bind fun ls => law fun c => ls ++ [C.lesson M (C.forecast M ls) c]

/-! ## Its analysis -/

/-- How much more often the test accepts true bits than simulated ones. -/
def advantage (z : I → V → ℤ) : ℝ := (unif Ω).ex fun ω =>
  ((unif (I → (W × Fin M) × F2)).pr fun s => C.test ω (fun p => C.view p (s p).1.1) = true) -
    (unif (I → (W × Fin M) × F2)).pr fun s => C.test ω (fun p => C.fake M z p (s p)) = true

/-- The probability that too few of the simulated bits are fresh. -/
def scarcity (z : I → V → ℤ) : ℝ := (unif (I → (W × Fin M) × F2)).pr fun s => C.Scarce M z fun p => (s p).1

variable {M} {z : I → V → ℤ}

/-- On average the nudge points towards the true bits. -/
theorem ex_nudge_mul (hz : ∀ p y, (z p y).natAbs ≤ M) :
    ((unif (Ω × (I → (W × Fin M) × F2))).ex fun c => ∑ p, (unif W).ex fun w =>
      C.nudge (C.lesson M z c) p (C.view p w).1 (z p (C.view p w).1) * (M * sign (C.view p w).2 - z p (C.view p w).1)) =
      2 * M * (C.advantage M z + C.scarcity M z * (C.confidence M z - C.score z)) := by
  have pos : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  have split (l : Lesson I V Ω) : (∑ p, (unif W).ex fun w =>
      C.nudge l p (C.view p w).1 (z p (C.view p w).1) * (M * sign (C.view p w).2 - z p (C.view p w).1)) =
      2 * M * ((∑ p, (unif ((W × Fin M) × F2)).ex fun a =>
        (C.probe l p (C.view p a.1.1) : ℝ) - C.probe l p (C.fake M z p a)) +
          l.2.2.2.toInt * (C.confidence M z - C.score z)) := by
    rw [confidence, score, ← sum_sub_distrib, mul_sum, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [ex_unif_pair, ex_unif_pair, ← Law.ex_sub, ← Law.ex_const_mul, ← Law.ex_add, ← Law.ex_const_mul]
    refine Law.ex_congr _ fun w => ?_
    have slope := slope_mul_error (hz p (C.view p w).1) (fun b => C.probe l p ((C.view p w).1, b)) (C.view p w).2
    rw [mul_add]
    refine Eq.trans ?_ (congrArg (· + _) slope)
    rw [nudge, ← sign_guess_mul]
    push_cast
    field_simp
    ring
  rw [Law.ex_congr _ fun c => split _, Law.ex_const_mul, Law.ex_add, Law.ex_mul_const, ex_unif_pair, ex_unif_pair]
  refine congrArg _ (congrArg₂ _ (Law.ex_congr _ fun ω => ?_) (congrArg (· * _) ?_))
  · rw [← ex_toInt, ← ex_toInt]
    exact (hybrid_sum C.rank (fun q => (C.test ω q).toInt) (fun p (a : (W × Fin M) × F2) => C.view p a.1.1)
      (C.fake M z)).symm
  · simp only [lesson, ex_toInt, decide_eq_true_eq, Law.ex_const, scarcity]

/-- One round lowers the expected error. -/
theorem ex_error_le (hz : ∀ p y, (z p y).natAbs ≤ M) :
    ((unif (Ω × (I → (W × Fin M) × F2))).ex fun c =>
      C.error M fun p y => clip M (z p y + C.nudge (C.lesson M z c) p y (z p y))) ≤
      C.error M z + 9 * t - 4 * M * (C.advantage M z + C.scarcity M z * (C.confidence M z - C.score z)) := by
  have point (l : Lesson I V Ω) (p : I) (y : V) (k : ℤ) (b : F2) :
      ((clip M (k + C.nudge l p y k) : ℝ) - M * sign b) ^ 2 ≤
        ((k : ℝ) - M * sign b) ^ 2 + 9 - 2 * (C.nudge l p y k * (M * sign b - k)) := by
    have small : -3 ≤ C.nudge l p y k ∧ C.nudge l p y k ≤ 3 := by
      have h1 : C.probe l p (y, 1) = 1 ∨ C.probe l p (y, 1) = 0 := toInt_cases _
      have h0 : C.probe l p (y, 0) = 1 ∨ C.probe l p (y, 0) = 0 := toInt_cases _
      unfold nudge
      obtain e | e := toInt_cases l.2.2.2 <;> obtain e' | e' := sign_cases (guess k) <;> rw [e, e'] <;> omega
    have lower : (-3 : ℝ) ≤ C.nudge l p y k := by exact_mod_cast small.1
    have upper : (C.nudge l p y k : ℝ) ≤ 3 := by exact_mod_cast small.2
    refine (clip_sub_sq_le ..).trans ?_
    push_cast
    nlinarith
  refine (Law.ex_mono _ fun c => sum_le_sum fun p _ => Law.ex_mono _ fun w => point ..).trans_eq ?_
  have mean := C.ex_nudge_mul hz
  simp only [Law.ex_sub, Law.ex_add, Law.ex_const, Law.ex_const_mul, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  rw [mean, sum_const, card_univ, Fintype.card_congr C.rank, Fintype.card_fin, nsmul_eq_mul, error]
  ring

omit [DecidableEq I] [Finite Ω] [Nonempty Ω] in
/-- By Hoeffding's inequality, a modest forecaster leaves enough bits fresh. -/
theorem scarcity_le (hz : ∀ p y, (z p y).natAbs ≤ M) {u : ℝ} (hu : 0 ≤ u)
    (modest : C.confidence M z + C.needed + u ≤ t + 1) : C.scarcity M z ≤ Real.exp (-(2 * u ^ 2 / t)) := by
  have size : Fintype.card I = t := (Fintype.card_congr C.rank).trans (Fintype.card_fin t)
  let X (p : I) (a : (W × Fin M) × F2) : ℝ := if (z p (C.view p a.1.1).1).natAbs ≤ a.1.2.val then 1 else 0
  have tail := Law.hoeffding_lower (μ := fun _ => unif ((W × Fin M) × F2)) (S := univ) (X := X) (l := fun _ => 0)
    (u := fun _ => 1) (fun _ _ _ _ => by simp only [X]; split_ifs <;> norm_num) hu
  have mean (p : I) :
      (unif ((W × Fin M) × F2)).ex (X p) = 1 - (unif W).ex fun w => (z p (C.view p w).1).natAbs / M := by
    have fresh (w : W) : ((unif (Fin M)).ex fun level => (unif F2).ex fun b => X p ((w, level), b)) =
        1 - (z p (C.view p w).1).natAbs / M := by
      rw [← pr_le_level (hz _ _), Law.pr_eq]
      exact Law.ex_congr _ fun level => Law.ex_const _ (X p ((w, level), 0))
    rw [ex_unif_pair, ex_unif_pair, Law.ex_congr _ fresh, Law.ex_sub, Law.ex_const]
  simp only [mean, sum_sub_distrib, sub_zero, one_pow, sum_const, card_univ, size, nsmul_eq_mul, mul_one] at tail
  rw [scarcity, unif_fun]
  refine (Law.pr_mono _ fun s few => ?_).trans tail
  have few : (#{p | (z p (C.view p (s p).1.1).1).natAbs ≤ (s p).1.2.val} + 1 : ℝ) ≤ C.needed := by exact_mod_cast few
  unfold confidence at modest
  simp only [X, sum_boole]
  linarith

omit [DecidableEq I] [Finite Ω] [Nonempty Ω] in
theorem score_le (z : I → V → ℤ) : C.score z ≤ t := by
  refine (sum_le_sum fun p _ => Law.ex_le_const _ (c := 1) fun w => ?_).trans (by simp [Fintype.card_congr C.rank])
  rw [sign_mul_sign]
  split_ifs <;> norm_num

omit [Fintype I] [Finite W] [Nonempty W] [Finite Ω] [Nonempty Ω] [NeZero M] in
theorem natAbs_forecast_le (ls : List (Lesson I V Ω)) (p : I) (y : V) : (C.forecast M ls p y).natAbs ≤ M := by
  obtain rfl | ⟨ls, l, rfl⟩ := ls.eq_nil_or_concat
  · exact Nat.zero_le _
  · rw [forecast, List.concat_eq_append, List.foldl_append]
    exact natAbs_clip_le ..

/-- **The learning lemma.** Suppose that the test has advantage `γ` whenever enough bits are fresh. Then in some round
the forecaster noticeably often scores more than the number of bits that need not be fresh, less a margin `u`. -/
theorem exists_accurate {γ u : ℝ} (hu : 0 ≤ u) (notices : ∀ z, γ - C.scarcity M z ≤ C.advantage M z) :
    ∃ k < M ^ 2, γ / (t + 1) - Real.exp (-(2 * u ^ 2 / t)) - 3 / M ≤
      (C.train M k).pr fun ls => t - C.needed - u < C.score (C.forecast M ls) := by
  have pos : (0 : ℝ) < M := Nat.cast_pos.2 (NeZero.pos M)
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have rare (z : I → V → ℤ) (hz : ∀ p y, (z p y).natAbs ≤ M) := C.scarcity_le hz hu
  have hδ := (Real.exp_pos (-(2 * u ^ 2 / t))).le
  generalize Real.exp (-(2 * u ^ 2 / t)) = δ at rare hδ ⊢
  -- Unless the forecaster is accurate, the round makes progress.
  have progress (z : I → V → ℤ) (hz : ∀ p y, (z p y).natAbs ≤ M) :
      γ - (t + 1) * (δ + if t - C.needed - u < C.score z then 1 else 0) ≤
        C.advantage M z + C.scarcity M z * (C.confidence M z - C.score z) := by
    have := notices z
    have h0 : 0 ≤ C.scarcity M z := Law.pr_nonneg ..
    have h1 : C.scarcity M z ≤ 1 := Law.pr_le_one ..
    have sure : 0 ≤ C.confidence M z := sum_nonneg fun p _ => Law.ex_nonneg _ _ fun w => by positivity
    have worst := mul_le_mul_of_nonneg_left (show -t ≤ C.confidence M z - C.score z by linarith [C.score_le z]) h0
    have := mul_nonneg ht hδ
    split_ifs with accurate
    · linarith [mul_le_mul_of_nonneg_left h1 ht]
    · obtain overconfident | modest := le_total 1 (C.confidence M z - C.score z)
      · linarith [mul_le_mul_of_nonneg_left overconfident h0]
      · have := rare z hz (by linarith [not_lt.1 accurate])
        linarith [mul_le_mul_of_nonneg_left this ht]
  by_contra! never
  have falls (k : ℕ) (hk : k ≤ M ^ 2) :
      ((C.train M k).ex fun ls => C.error M (C.forecast M ls)) ≤ t * M ^ 2 - k * (t + 1) := by
    induction k with
    | zero =>
      have square (b : F2) : ((sign b : ℤ) : ℝ) ^ 2 = 1 := by rw [sq, sign_mul_sign, ite_eq_left rfl]
      simp [train, error, forecast, mul_pow, square, Fintype.card_congr C.rank]
    | succ k ih =>
      have step (ls : List (Lesson I V Ω)) :
          ((law fun c => ls ++ [C.lesson M (C.forecast M ls) c]).ex fun ls => C.error M (C.forecast M ls)) ≤
            C.error M (C.forecast M ls) + 9 * t -
              4 * M * (γ - (t + 1) * (δ + if t - C.needed - u < C.score (C.forecast M ls) then 1 else 0)) := by
        have hz := C.natAbs_forecast_le (M := M) ls
        refine le_trans (le_of_eq ?_) ((C.ex_error_le hz).trans
          (sub_le_sub_left (mul_le_mul_of_nonneg_left (progress _ hz) (by positivity)) _))
        exact (ex_law ..).trans (Law.ex_congr _ fun c => congrArg _ (funext₂ fun p y => List.foldl_append ..))
      rw [train, Law.ex_bind]
      refine (Law.ex_mono _ step).trans ?_
      simp only [Law.ex_sub, Law.ex_add, Law.ex_const, Law.ex_const_mul, ← Law.pr_eq]
      have seldom := mul_le_mul_of_nonneg_left (never k hk).le (by positivity : (0 : ℝ) ≤ M * (t + 1))
      rw [show M * (t + 1) * (γ / (t + 1) - δ - 3 / M) = M * γ - M * (t + 1) * δ - 3 * (t + 1) by field_simp] at seldom
      push_cast
      linarith [ih (by omega)]
  have last := (Law.ex_nonneg _ _ fun ls => sum_nonneg fun p _ => Law.ex_nonneg _ _ fun w => sq_nonneg _).trans
    (falls _ le_rfl)
  push_cast at last
  linarith [pow_pos pos 2]

end Column
end OneWayHelp.Generator
