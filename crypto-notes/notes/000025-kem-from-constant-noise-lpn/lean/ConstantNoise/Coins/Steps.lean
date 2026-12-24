import Shared.Probability.Basic

/-!
# Biased coins, and choosing a step of a hybrid argument

In both reductions a run of the experiment is the toss of a coin, which shows heads if the output is 1. It takes about
1 / `info p p'` tosses to tell the probabilities p and p' apart. If both are multiplied by a small α, then this number
grows by 1 / α and not by 1 / α².
-/

noncomputable section
namespace ConstantNoise
variable {p p' lo hi c c' α : ℝ}

theorem ex_toss (toss : Law Bool) (φ : Bool → ℝ) :
    toss.ex φ = toss.pr (· = true) * φ true + (1 - toss.pr (· = true)) * φ false := by
  rw [← toss.ex_ite]
  exact toss.ex_congr fun b => by cases b <;> rfl

/-- Two stages succeed one after the other. -/
theorem mul_le_pr_bind {X Y : Type} {μ : Law X} {f : X → Law Y} {good : X → Prop} {success : Y → Prop} {a b : ℝ}
    (likely : a ≤ μ.pr good) (b0 : 0 ≤ b) (next : ∀ x, good x → b ≤ (f x).pr success) : a * b ≤ (μ.bind f).pr success := by
  classical
  refine le_trans ?_ (μ.ex_mono (φ := fun x => if good x then b else 0) fun x => ?_)
  · rw [Law.ex_ite, mul_zero, add_zero]
    exact mul_le_mul_of_nonneg_right likely b0
  · split_ifs with h
    exacts [next x h, Law.pr_nonneg _ _]

/-- The paper's I(p, p'). It is close to (√p' - √p)² if p / p' is close to 1. -/
def info (p p' : ℝ) : ℝ := (p' - p) ^ 2 / (4 * max p p')

theorem info_comm (p p' : ℝ) : info p p' = info p' p := by
  rw [info, info, max_comm]
  ring

theorem info_of_le (h : p ≤ p') : info p p' = (p' - p) ^ 2 / (4 * p') := by rw [info, max_eq_right h]

theorem info_mul (pos : 0 < α) (p p' : ℝ) : info (p * α) (p' * α) = info p p' * α := by
  wlog h : p ≤ p' generalizing p p'
  · rw [info_comm, this p' p (le_of_not_ge h), info_comm]
  rw [info_of_le h, info_of_le (mul_le_mul_of_nonneg_right h pos.le), ← mul_assoc,
    show (p' * α - p * α) ^ 2 = (p' - p) ^ 2 * α * α by ring, mul_div_mul_right _ _ pos.ne']
  ring

/-- Probabilities that are further apart are easier to tell apart. -/
theorem info_mono (nonneg : 0 ≤ p) (lt : p < p') (below : lo ≤ p) (above : p' ≤ hi) : info p p' ≤ info lo hi := by
  rw [info_of_le lt.le, info_of_le (by linarith), div_le_div_iff₀ (by linarith) (by linarith)]
  have ratio : (p' - p) * hi ≤ (hi - lo) * p' := by nlinarith
  have := mul_le_mul (show p' - p ≤ hi - lo by linarith) ratio (mul_nonneg (by linarith) (by linarith)) (by linarith)
  linarith

/-- A step of the square root from `c` to `c'` gives almost (c' - c)². -/
theorem info_sq (pos : 0 < c) (le : c ≤ c') : (c' - c) ^ 2 * (c / c') ≤ info (c ^ 2) (c' ^ 2) := by
  have pos' : 0 < c' := pos.trans_le le
  rw [info_of_le (pow_le_pow_left₀ pos.le le 2), ← mul_div_assoc, div_le_div_iff₀ pos' (by positivity)]
  have : 0 ≤ ((c' - c) ^ 2) ^ 2 * c' := by positivity
  linarith

/-- **Choosing a step.** A sequence that starts below its thresholds and ends above them crosses them in some step. -/
theorem exists_step (p c : ℕ → ℝ) {K : ℕ} (first : p 0 ≤ c 0) (last : c K < p K) :
    ∃ i < K, p i ≤ c i ∧ c (i + 1) < p (i + 1) := by
  induction K with
  | zero => exact absurd first (not_le.2 last)
  | succ K ih =>
    rcases le_or_gt (p K) (c K) with h | h
    · exact ⟨K, K.lt_succ_self, h, last⟩
    · exact (ih h).imp fun i hi => ⟨by omega, hi.2⟩

end ConstantNoise
