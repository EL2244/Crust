import WorstCaseCodes.Reduction.PartialDetector

/-!
# Recognizing a steady recipe by sampling

The decoder estimates three second moments and tests the inequalities (3.8) with the slack 2. If the estimates are accurate,
every recipe that is steady with the slack 1 passes, and every recipe that passes is steady with the slack 3.
-/

noncomputable section
namespace WorstCaseCodes
open Complexity Cryptography

/-- A test of the ratio of two numbers, from estimates `s / M` and `s' / M` that are accurate to within `x`. -/
private theorem ratio_test {M N : ℕ} {s s' : ℤ} {V V' x : ℝ} (hM : 0 < M) (hN : 0 < N) (near : |s / M - V| < x)
    (near' : |s' / M - V'| < x) (fine : 4 * x ≤ 1 / N * V) :
    (V' ≤ (1 + 1 * (1 / N)) * V → N * s' ≤ (N + 2) * s) ∧ (N * s' ≤ (N + 2) * s → V' ≤ (1 + 3 * (1 / N)) * V) := by
  have M_pos : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have N_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have test : N * s' ≤ (N + 2) * s ↔ (s' / M : ℝ) ≤ (1 + 2 * (1 / N)) * (s / M) := by
    rw [show (1 + 2 * (1 / N)) * (s / M : ℝ) = (N + 2) * s / N / M by field_simp, div_le_div_iff_of_pos_right M_pos,
      le_div_iff₀' N_pos]
    norm_cast
  have pos := one_div_pos.2 N_pos
  have small := mul_le_of_le_one_left ((abs_nonneg _).trans near.le) ((div_le_one N_pos).2 (Nat.one_le_cast.2 hN))
  rw [abs_lt] at near near'
  rw [test]
  constructor <;> intro <;> linarith [mul_lt_mul_of_pos_left near.1 pos, mul_lt_mul_of_pos_left near.2 pos]

/-- The union bound for three samples. -/
private theorem pr_three_le {X Y : Type} {μ₀ μ₁ μ₂ : Law X} {E₀ E₁ E₂ : X → Prop} {f : X → X → X → Y} {E : Y → Prop} {p : ℝ}
    (h₀ : μ₀.pr (¬E₀ ·) ≤ p / 3) (h₁ : μ₁.pr (¬E₁ ·) ≤ p / 3) (h₂ : μ₂.pr (¬E₂ ·) ≤ p / 3)
    (fine : ∀ a b c, E₀ a → E₁ b → E₂ c → E (f a b c)) :
    (μ₀.bind fun a => μ₁.bind fun b => μ₂.map (f a b)).pr (¬E ·) ≤ p := by
  have nonneg := (μ₀.pr_nonneg _).trans h₀
  refine (μ₀.ex_le_add_pr (bad := (¬E₀ ·)) (add_nonneg nonneg nonneg) (fun _ => Law.pr_le_one _ _) fun a ha => ?_).trans
    (by linarith)
  refine (μ₁.ex_le_add_pr (bad := (¬E₁ ·)) nonneg (fun _ => Law.pr_le_one _ _) fun b hb => ?_).trans (by linarith)
  exact (μ₂.pr_mono fun c => mt (fine a b c (not_not.1 ha) (not_not.1 hb))).trans h₂

variable {h : ℕ} {P : Params h}

/-- The probability of a wrong verdict that the decoder can afford for each candidate. -/
def Params.slip (P : Params h) : ℝ := 1 / (P.n * (P.rounds + 1) * Fintype.card P.Choice)

theorem Params.InRange.pr_inaccurate_le (hP : P.InRange) (μ : Law F2) :
    ((score P.samples μ).pr fun s => 1 / P.precision ≤ |(s : ℝ) / P.samples - bias μ|) ≤ P.slip / 3 := by
  have pos : (0 : ℝ) < P.precision := Nat.cast_pos.2 hP.precision_pos
  have n_pos : (0 : ℝ) < P.n := Nat.cast_pos.2 hP.n_pos
  have choices : (0 : ℝ) < Fintype.card P.Choice := Nat.cast_pos.2 (Fintype.card_pos_iff.2 hP.nonempty_choice)
  have enough : (3 * P.n * (P.rounds + 1) * Fintype.card P.Choice * P.precision ^ 2 : ℝ) ≤ P.samples := by
    norm_cast
    unfold Params.samples
    omega
  rw [Params.slip]
  generalize (Fintype.card P.Choice : ℝ) = c at *
  calc _ ≤ 1 / (P.samples * (1 / P.precision : ℝ) ^ 2) := pr_score_far_le μ Params.samples_pos (one_div_pos.2 pos)
    _ ≤ 1 / (3 * P.n * (P.rounds + 1) * c * P.precision ^ 2 * (1 / P.precision : ℝ) ^ 2) := by gcongr
    _ = _ := by field_simp

namespace Recipe
variable (R : Recipe P) (solver : Solver P.k P.m)

/-- The verdict on a recipe is right. Between the two slacks, either verdict is. -/
structure RightVerdict (passed : Bool) : Prop where
  complete : R.Steady solver 1 → passed
  sound : passed → R.Steady solver 3

theorem rightVerdict_of_accurate (hP : P.InRange) {s₀ s₁ s₂ : ℤ}
    (near₀ : |s₀ / P.samples - (R.layered solver).V R.p R.q| < 1 / P.precision)
    (near₁ : |s₁ / P.samples - (R.layered solver).V (R.p + 1) R.q| < 1 / P.precision)
    (near₂ : |s₂ / P.samples - (R.layered solver).V (R.p + 1) (R.q + 1)| < 1 / P.precision) :
    R.RightVerdict solver (R.Usable ∧ P.samples ≤ 2 * P.A ^ 2 * s₀ ∧ P.N * s₁ ≤ (P.N + 2) * s₀ ∧
      P.N ^ (R.level.val + 1) * s₂ ≤ (P.N ^ (R.level.val + 1) + 2) * s₁) := by
  have α_pos := pow_pos hP.α_pos 2
  have accuracy {l : ℕ} (hl : l ≤ h) : 1 / P.precision ≤ P.α ^ 2 * P.ω ^ l / 16 := by
    linarith [Params.one_div_precision (P := P), mul_le_mul_of_nonneg_left (hP.ω_pow_le hl) α_pos.le]
  have fine {l : ℕ} (hl : l ≤ h) {V : ℝ} (signal : P.α ^ 2 ≤ 3 * V) : 4 * (1 / P.precision) ≤ P.ω ^ l * V := by
    linarith [accuracy hl, mul_le_mul_of_nonneg_right signal (pow_pos hP.ω_pos l).le, mul_pos α_pos (pow_pos hP.ω_pos l)]
  have noticeable : P.samples ≤ 2 * P.A ^ 2 * s₀ ↔ P.α ^ 2 / 2 ≤ s₀ / P.samples := by
    have : (0 : ℝ) < P.A := Nat.cast_pos.2 hP.A_pos
    rw [Params.α, one_div_pow, div_div, div_le_div_iff₀ (by positivity) (Nat.cast_pos.2 Params.samples_pos), one_mul,
      mul_comm (s₀ : ℝ), mul_comm _ (2 : ℝ)]
    norm_cast
  have coarse := abs_lt.1 (near₀.trans_le (accuracy h.zero_le))
  rw [pow_zero] at coarse
  have inside (signal) := ratio_test Params.samples_pos hP.N_pos near₀ near₁ (pow_one P.ω ▸ fine hP.h_pos signal :)
  have outside (usable : R.Usable) (signal : P.α ^ 2 ≤ 3 * (R.layered solver).V R.p R.q) :=
    ratio_test Params.samples_pos (Nat.pow_pos hP.N_pos (n := R.level.val + 1)) near₁ near₂ (by
      rw [Nat.cast_pow, ← one_div_pow]
      exact fine usable.level_lt (by linarith [(R.layered solver).V_le_succ_left (q := R.q) R.p.2]))
  simp only [Nat.cast_pow, ← one_div_pow] at outside
  constructor <;> rw [decide_eq_true_iff, noticeable]
  · rintro ⟨usable, signal, first, second⟩
    exact ⟨usable, by linarith, (inside (by linarith)).1 first, (outside usable (by linarith)).1 second⟩
  · rintro ⟨usable, signal, first, second⟩
    exact ⟨usable, by linarith, (inside (by linarith)).2 first, (outside usable (by linarith)).2 second⟩

/-- **The check is seldom wrong.** -/
theorem pr_wrongVerdict_le (hP : P.InRange) : (R.check solver).pr (¬R.RightVerdict solver ·) ≤ P.slip := by
  have rare (p q : ℕ) := hP.pr_inaccurate_le (R.agreement solver p q)
  simp only [bias_agreement, ← not_lt (b := (1 / P.precision : ℝ))] at rare
  unfold check
  exact pr_three_le (rare _ _) (rare _ _) (rare _ _) fun _ _ _ => R.rightVerdict_of_accurate solver hP

end Recipe
end WorstCaseCodes
