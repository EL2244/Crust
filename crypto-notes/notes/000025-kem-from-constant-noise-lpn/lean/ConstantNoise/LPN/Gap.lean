import ConstantNoise.Coins.Steps
import Shared.LinearAlgebra.Estimates

/-!
# The size of the gap

One of the 64 columns moves the square root of the probability by √α / 3200. The common noise bit of a bucket costs an
eighth of this gap. The solver then joins about 1 / (32 α) runs into one toss, which shows heads if any of them does.
This loses 7% of the information, and afterwards no number depends on α. In particular there are so few tosses that
each of them can afford to fill buckets of its own.
-/

noncomputable section
namespace ConstantNoise.LPN
variable {x y κ : ℝ} {B : ℕ}

/-- Keep heads only with probability `r`. -/
def thin (r : ℝ) (toss : Law Bool) : Law Bool := toss.bind fun heads => (coin r).map fun keep => heads && keep

theorem pr_thin {r : ℝ} (r0 : 0 ≤ r) (r1 : r ≤ 1) (toss : Law Bool) :
    (thin r toss).pr (· = true) = r * toss.pr (· = true) := by
  rw [thin, Law.pr_bind, ex_toss]
  simp [Law.pr_map, pr_coin r0 r1, Law.pr_pure, mul_comm]

/-- Heads if any of `B` tosses shows heads. -/
def anyOf (B : ℕ) (toss : Law Bool) : Law Bool := (toss.iid (Fin B)).map fun r => decide (∃ i, r i = true)

theorem pr_anyOf (toss : Law Bool) : (anyOf B toss).pr (· = true) = 1 - (1 - toss.pr (· = true)) ^ B := by
  have none := toss.pr_iid_forall (ι := Fin B) fun r => ¬r = true
  rw [Law.pr_not, Fintype.card_fin] at none
  rw [← none, ← Law.pr_not, anyOf, Law.pr_map]
  exact Law.pr_congr _ fun r => by simp

/-- There are thresholds p < p' between `x` and `y` with the information `I`, and `lo ≤ p' ≤ hi`. -/
def Apart (I lo hi x y : ℝ) : Prop :=
  ∃ p p', 0 ≤ p ∧ p < p' ∧ min x y ≤ p ∧ p' ≤ max x y ∧ I * (4 * p') ≤ (p' - p) ^ 2 ∧ lo ≤ p' ∧ p' ≤ hi

/-- In the right unit, a step goes from `u` to `v` or back across the squares of `c` and c + 1/3200. Then any number `μ`
that keeps 7/8 of this distance from `u` is apart from it. -/
theorem apart_of_step {c u v μ : ℝ} (c0 : 0.236 ≤ c) (c1 : c ≤ 1.021) (u0 : 0 ≤ u) (μ0 : 0 ≤ μ) (low : min u v ≤ c ^ 2)
    (high : max u v = (c + 1 / 3200) ^ 2) (keeps : 7 / 8 * |v - u| ≤ |μ - u|) : Apart 7.44e-8 0.025 1.05 u μ := by
  obtain ⟨d, hd⟩ : ∃ d, d = 7 / 8 * ((c + 1 / 3200) ^ 2 - c ^ 2) := ⟨_, rfl⟩
  have large : 0.236 * c ≤ c ^ 2 := by nlinarith only [c0]
  have small : c ^ 2 ≤ 1.021 * c := by nlinarith only [c0, c1]
  rw [← max_sub_min_eq_abs, ← max_sub_min_eq_abs] at keeps
  have min0 := le_min u0 μ0
  have := min_le_left u v
  have := le_max_left u v
  have := min_le_left u μ
  have := le_max_left u μ
  rcases le_total (max u μ) ((c + 1 / 3200) ^ 2 + d) with h | h
  · refine ⟨max u μ - d, max u μ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try linarith
    rw [sub_sub_cancel]; subst hd; linarith
  · refine ⟨(c + 1 / 3200) ^ 2, (c + 1 / 3200) ^ 2 + d, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try linarith
    rw [add_sub_cancel_left]; subst hd; linarith

/-- The probability of a toss that joins `B` thinned runs. It is almost `κ` times that of a run. -/
def amplified (κ : ℝ) (B : ℕ) (x : ℝ) : ℝ := 1 - (1 - κ / B * x) ^ B

theorem joined_gap (pos : 0 < B) (le : x ≤ y) (y0 : 0 ≤ y) (y1 : y ≤ B) :
    (y - x) * (1 - y) ≤ (1 - x / B) ^ B - (1 - y / B) ^ B := by
  have B0 : (0 : ℝ) < B := Nat.cast_pos.2 pos
  have base : 0 ≤ 1 - y / B := sub_nonneg.2 ((div_le_one B0).2 y1)
  have bernoulli := one_add_mul_le_pow (a := -(y / B)) (by linarith) B
  rw [mul_neg, mul_div_cancel₀ _ B0.ne', ← sub_eq_add_neg, ← sub_eq_add_neg] at bernoulli
  refine le_trans ?_ (Real.mul_le_pow_sub_pow base (sub_le_sub_left (div_le_div_of_nonneg_right le B0.le) 1) B)
  refine (mul_le_mul_of_nonneg_left (bernoulli.trans (pow_le_pow_of_le_one base (sub_le_self _ (by positivity))
    (Nat.sub_le B 1))) (sub_nonneg.2 le)).trans (le_of_eq ?_)
  generalize (1 - y / B) ^ (B - 1) = t
  field_simp
  ring

/-- What the solver needs of the two probabilities of its coins. -/
def Visible (q₀ q₁ : ℝ) : Prop := 2.17e-9 ≤ info q₀ q₁ ∧ 7.5e-4 ≤ max q₀ q₁

theorem Apart.visible (h : Apart 7.44e-8 0.025 1.05 (32 * κ * x) (32 * κ * y)) (κ0 : 0 < κ) (κB : κ ≤ B) (x1 : x ≤ 1)
    (y1 : y ≤ 1) : Visible (amplified κ B x) (amplified κ B y) := by
  wlog le : x ≤ y generalizing x y
  · rw [Visible, info_comm, max_comm]
    exact this (by rwa [Apart, min_comm, max_comm]) y1 x1 (le_of_not_ge le)
  obtain ⟨p, p', p0, lt, below, above, gap, lo, hi⟩ := h
  have scaled := mul_le_mul_of_nonneg_left le (show 0 ≤ 32 * κ by linarith)
  rw [min_eq_left scaled] at below
  rw [max_eq_right scaled] at above
  have B0 : (0 : ℝ) < B := κ0.trans_le κB
  have yB : κ * y ≤ B := (mul_le_of_le_one_right κ0.le y1).trans κB
  let f (z : ℝ) := 1 - (1 - z / B) ^ B
  have mono {z z' : ℝ} (le : z ≤ z') (top : z' ≤ B) : f z ≤ f z' := sub_le_sub_left (pow_le_pow_left₀
    (sub_nonneg.2 ((div_le_one B0).2 top)) (sub_le_sub_left (div_le_div_of_nonneg_right le B0.le) 1) B) 1
  have slope {z : ℝ} (le : z ≤ p' / 32) : (p' / 32 - z) * 0.967 ≤ f (p' / 32) - f z := by
    have := joined_gap (Nat.cast_pos.1 B0) le (by linarith) (by linarith)
    have := mul_le_mul_of_nonneg_left (show 0.967 ≤ 1 - p' / 32 by linarith) (sub_nonneg.2 le)
    simp only [f]; linarith
  have zero : f 0 = 0 := by simp [f]
  have top : f (p' / 32) ≤ p' / 32 := by
    have := one_add_mul_le_pow (a := -(p' / 32 / B)) (by linarith [(div_le_one B0).2 (show p' / 32 ≤ B by linarith)]) B
    rw [mul_neg, mul_div_cancel₀ _ B0.ne', ← sub_eq_add_neg, ← sub_eq_add_neg] at this
    simp only [f]; linarith
  have far := slope (z := p / 32) (by linarith)
  have high := slope (z := 0) (by linarith)
  have upper : f (p' / 32) ≤ f (κ * y) := mono (by linarith) yB
  simp only [amplified, div_mul_eq_mul_div]
  show Visible (f _) (f _)
  refine ⟨le_trans ?_ (info_mono (p := f (p / 32)) (zero ▸ mono (by linarith) (by linarith)) (by linarith)
    (mono (by linarith) (by linarith)) upper), le_max_of_le_right (by linarith)⟩
  rw [info_of_le (by linarith), le_div_iff₀ (by linarith)]
  linarith only [pow_le_pow_left₀ (by linarith) far 2, gap, top, lo]

/-- The thresholds for the search. -/
theorem Visible.thresholds {q₀ q₁ : ℝ} (h : Visible q₀ q₁) (le₀ : q₀ ≤ 1) (le₁ : q₁ ≤ 1) :
    ∃ p₀ p₁, (0 ≤ p₀ ∧ p₀ ≤ 1) ∧ (0 ≤ p₁ ∧ p₁ ≤ 1) ∧ info p₀ p₁ = 2.17e-9 ∧ |p₁ - p₀| ≤ 0.0035 * max p₀ p₁ ∧
      (p₁ - p₀) * (q₀ - p₀) ≤ 0 ∧ 0 ≤ (p₁ - p₀) * (q₁ - p₁) := by
  wlog le : q₀ ≤ q₁ generalizing q₀ q₁
  · obtain ⟨p₁, p₀, a, b, c, d, e, f⟩ := this (by rwa [Visible, info_comm, max_comm]) le₁ le₀ (le_of_not_ge le)
    exact ⟨p₀, p₁, b, a, by rwa [info_comm], by rwa [abs_sub_comm, max_comm], by linarith only [f], by linarith only [e]⟩
  obtain ⟨gap, high⟩ := h
  rw [max_eq_right le] at high
  rw [info_of_le le, le_div_iff₀ (by linarith)] at gap
  obtain ⟨δ, δ0, square⟩ : ∃ δ : ℝ, 0 ≤ δ ∧ δ ^ 2 = 2.17e-9 * (4 * q₁) := ⟨_, Real.sqrt_nonneg _, Real.sq_sqrt (by linarith)⟩
  have small : δ ≤ 0.0035 * q₁ := le_of_sq_le_sq (by nlinarith only [square, high]) (by linarith)
  have within : δ ≤ q₁ - q₀ := le_of_sq_le_sq (square ▸ gap) (by linarith)
  refine ⟨q₁ - δ, q₁, ⟨by linarith, by linarith⟩, ⟨by linarith, le₁⟩, ?_, ?_, ?_, by simp⟩
  · rw [info_of_le (by linarith), sub_sub_cancel, square, mul_div_cancel_right₀ _ (by linarith)]
  · rwa [sub_sub_cancel, abs_of_nonneg δ0, max_eq_right (by linarith)]
  · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)

end ConstantNoise.LPN
