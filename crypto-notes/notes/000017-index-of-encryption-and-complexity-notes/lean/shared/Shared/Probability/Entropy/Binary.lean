import Shared.Probability.Entropy.Shannon
import Shared.LinearAlgebra.Convexity
import Shared.LinearAlgebra.Estimates

/-! # The binary entropy function

`binaryEntropy` is Mathlib's `Real.binEntropy`, measured in bits. -/

noncomputable section

open Real

variable {p q : ℝ}

@[simp] theorem binaryEntropy_zero : binaryEntropy 0 = 0 := by simp [binaryEntropy]
@[simp] theorem binaryEntropy_one : binaryEntropy 1 = 0 := by simp [binaryEntropy]
theorem binaryEntropy_half : binaryEntropy (1 / 2) = 1 := by
  rw [binaryEntropy, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, logb_one_div, logb_two_two]
  norm_num
@[simp] theorem binaryEntropy_one_sub (p : ℝ) : binaryEntropy (1 - p) = binaryEntropy p := by
  rw [binaryEntropy, binaryEntropy, sub_sub_cancel]
  ring
/-- Binary entropy in nats. -/
theorem binaryEntropy_mul_log_two (p : ℝ) : binaryEntropy p * log 2 = -p * log p - (1 - p) * log (1 - p) := by
  rw [binaryEntropy, sub_mul, mul_assoc, mul_assoc, logb_mul_log one_lt_two, logb_mul_log one_lt_two]
theorem binaryEntropy_eq_div (p : ℝ) : binaryEntropy p = (-p * log p - (1 - p) * log (1 - p)) / log 2 :=
  (eq_div_iff log_two_pos.ne').2 (binaryEntropy_mul_log_two p)
theorem binaryEntropy_eq_binEntropy_div (p : ℝ) : binaryEntropy p = binEntropy p / log 2 := by
  rw [binaryEntropy_eq_div, binEntropy, log_inv, log_inv]
  ring

/-- The entropy of an event. -/
theorem Law.entropy_indicator {Ω : Type*} (μ : Law Ω) (E : Ω → Prop) [DecidablePred E] :
    (μ.map fun ω => decide (E ω)).entropy = binaryEntropy (μ.pr E) := by
  rw [Law.map_eq_coin, Law.entropy_coin (μ.pr_nonneg _) (μ.pr_le_one _)]
  simp only [decide_eq_true_eq]

theorem binaryEntropy_nonneg (h0 : 0 ≤ p) (h1 : p ≤ 1) : 0 ≤ binaryEntropy p :=
  Law.entropy_coin h0 h1 ▸ Law.entropy_nonneg _
/-- Gibbs' inequality for coins: the graph lies below its tangent at `q`. -/
theorem binaryEntropy_le_tangent (h0 : 0 ≤ p) (h1 : p ≤ 1) (q0 : 0 < q) (q1 : q < 1) :
    binaryEntropy p ≤ -p * logb 2 q - (1 - p) * logb 2 (1 - q) := by
  have h := Law.entropy_le_crossEntropy (μ := coin p) (ν := coin q) fun b _ => by
    rw [Law.mem_support_iff_pos, mass_coin q0.le q1.le]
    split_ifs <;> linarith
  rw [Law.entropy_coin h0 h1, ex_coin h0 h1, mass_coin q0.le q1.le, mass_coin q0.le q1.le, ite_eq_left rfl,
    ite_eq_right Bool.false_ne_true] at h
  linarith
theorem binaryEntropy_le_one (h0 : 0 ≤ p) (h1 : p ≤ 1) : binaryEntropy p ≤ 1 := by
  simpa [Law.entropy_coin h0 h1] using (coin p).entropy_le_of_card_le (k := 1) (by simp)

theorem binaryEntropy_lt_binaryEntropy (h0 : 0 ≤ p) (lt : p < q) (half : q ≤ 1 / 2) : binaryEntropy p < binaryEntropy q := by
  simp only [binaryEntropy_eq_binEntropy_div]
  exact div_lt_div_of_pos_right (binEntropy_strictMonoOn ⟨h0, by linarith⟩ ⟨by linarith, by linarith⟩ lt) log_two_pos
theorem binaryEntropy_le_binaryEntropy (h0 : 0 ≤ p) (le : p ≤ q) (half : q ≤ 1 / 2) : binaryEntropy p ≤ binaryEntropy q :=
  le.eq_or_lt.elim (fun e => e ▸ le_rfl) fun lt => (binaryEntropy_lt_binaryEntropy h0 lt half).le
theorem strictMonoOn_binaryEntropy : StrictMonoOn binaryEntropy (Set.Icc 0 (1 / 2)) :=
  fun _ hp _ hq lt => binaryEntropy_lt_binaryEntropy hp.1 lt hq.2
theorem binaryEntropy_pos (h0 : 0 < p) (h1 : p < 1) : 0 < binaryEntropy p :=
  (div_pos (binEntropy_pos h0 h1) log_two_pos).trans_eq (binaryEntropy_eq_binEntropy_div p).symm
theorem binaryEntropy_lt_one (h0 : 0 ≤ p) (h1 : p ≤ 1) (ne : p ≠ 1 / 2) : binaryEntropy p < 1 := by
  refine lt_of_lt_of_eq ?_ binaryEntropy_half
  rcases lt_or_gt_of_ne ne with h | h
  · exact binaryEntropy_lt_binaryEntropy h0 h le_rfl
  · exact binaryEntropy_one_sub p ▸ binaryEntropy_lt_binaryEntropy (sub_nonneg.2 h1) (by linarith) le_rfl

/-! ## Concavity -/

theorem concaveOn_binaryEntropy : ConcaveOn ℝ (Set.Icc 0 1) binaryEntropy := by
  rw [funext binaryEntropy_eq_binEntropy_div]
  simpa only [smul_eq_mul, inv_mul_eq_div] using strictConcave_binEntropy.concaveOn.smul (inv_nonneg.2 log_two_pos.le)
/-- Jensen's inequality for the binary entropy function. -/
theorem Law.ex_binaryEntropy_le {Ω : Type*} (μ : Law Ω) {P : Ω → ℝ} (h0 : ∀ ω ∈ μ.support, 0 ≤ P ω)
    (h1 : ∀ ω ∈ μ.support, P ω ≤ 1) : (μ.ex fun ω => binaryEntropy (P ω)) ≤ binaryEntropy (μ.ex P) := by
  simpa only [Law.ex_eq_sum_support, smul_eq_mul] using
    concaveOn_binaryEntropy.le_map_sum (fun ω _ => μ.mass_nonneg ω) μ.sum_support_mass fun ω h => ⟨h0 ω h, h1 ω h⟩
theorem binaryEntropy_add_le (hp : 0 ≤ p) (hq : 0 ≤ q) (h : p + q ≤ 1) :
    binaryEntropy (p + q) ≤ binaryEntropy p + binaryEntropy q :=
  concaveOn_binaryEntropy.map_add_le ⟨le_rfl, zero_le_one⟩ binaryEntropy_zero.ge hp hq ⟨add_nonneg hp hq, h⟩
theorem abs_binaryEntropy_sub_le (p0 : 0 ≤ p) (p1 : p ≤ 1) (q0 : 0 ≤ q) (q1 : q ≤ 1) :
    |binaryEntropy p - binaryEntropy q| ≤ binaryEntropy |p - q| := by
  wlog le : q ≤ p generalizing p q
  · rw [abs_sub_comm, abs_sub_comm p]
    exact this q0 q1 p0 p1 (not_le.1 le).le
  have up := binaryEntropy_add_le q0 (sub_nonneg.2 le) (by linarith)
  have down := binaryEntropy_add_le (sub_nonneg.2 p1) (sub_nonneg.2 le) (by linarith)
  rw [add_sub_cancel] at up
  rw [sub_add_sub_cancel, binaryEntropy_one_sub, binaryEntropy_one_sub] at down
  rw [abs_of_nonneg (sub_nonneg.2 le), abs_le]
  constructor <;> linarith

/-! ## Estimates for small `p` -/

theorem two_mul_le_binaryEntropy (h0 : 0 ≤ p) (half : p ≤ 1 / 2) : 2 * p ≤ binaryEntropy p := by
  have h := concaveOn_binaryEntropy.chord_le_mul ⟨le_rfl, zero_le_one⟩ ⟨by norm_num, by norm_num⟩ h0 half
  rw [binaryEntropy_zero, binaryEntropy_half] at h
  linarith
theorem two_mul_min_le_binaryEntropy (h0 : 0 ≤ p) (h1 : p ≤ 1) : 2 * min p (1 - p) ≤ binaryEntropy p := by
  rcases le_total p (1 / 2) with h | h
  · linarith [two_mul_le_binaryEntropy h0 h, min_le_left p (1 - p)]
  · linarith [two_mul_le_binaryEntropy (sub_nonneg.2 h1) (by linarith), min_le_right p (1 - p), binaryEntropy_one_sub p]
theorem mul_logb_le_binaryEntropy (h0 : 0 ≤ p) (h1 : p ≤ 1) : p * logb 2 (1 / p) ≤ binaryEntropy p := by
  rw [logb_one_div, binaryEntropy]
  linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h1) (logb_nonpos one_lt_two (sub_nonneg.2 h1) (by linarith))]

private theorem neg_mul_log_le (h0 : 0 ≤ p) : -p * log p ≤ 1 - p := negMulLog_le_one_sub_self h0

theorem binaryEntropy_mul_log_two_le (h1 : p ≤ 1) : binaryEntropy p * log 2 ≤ p * (1 - log p) := by
  rw [binaryEntropy_mul_log_two]
  linarith [neg_mul_log_le (sub_nonneg.2 h1)]
/-- `h(p) ≤ p log (e / p)`. -/
theorem binaryEntropy_le_mul_logb (h1 : p ≤ 1) : binaryEntropy p ≤ p * logb 2 (exp 1 / p) := by
  rcases eq_or_ne p 0 with rfl | ne
  · simp
  refine le_of_mul_le_mul_right ((binaryEntropy_mul_log_two_le h1).trans_eq ?_) log_two_pos
  rw [mul_assoc, logb_mul_log one_lt_two, log_div (exp_pos 1).ne' ne, log_exp]
theorem binaryEntropy_le_three_mul_sqrt (h0 : 0 ≤ p) (h1 : p ≤ 1) : binaryEntropy p ≤ 3 * √p := by
  have root := mul_le_mul_of_nonneg_left (neg_mul_log_le (sqrt_nonneg p)) (sqrt_nonneg p)
  rw [log_sqrt h0, ← mul_assoc, mul_neg, mul_sub, mul_self_sqrt h0] at root
  have two : 2 / 3 ≤ log 2 := by linarith [log_two_gt_d9]
  linarith [binaryEntropy_mul_log_two_le h1, mul_le_mul_of_nonneg_left two (binaryEntropy_nonneg h0 h1)]
/-- Binary entropy tends to zero at zero. -/
theorem exists_binaryEntropy_le {ε : ℝ} (pos : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∀ p, 0 ≤ p → p ≤ δ → binaryEntropy p ≤ ε := by
  refine ⟨min (1 / 2) ((ε / 3) ^ 2), lt_min (by norm_num) (by positivity), min_le_left _ _, fun p h0 le => ?_⟩
  obtain ⟨half, small⟩ := le_min_iff.1 le
  linarith [binaryEntropy_le_three_mul_sqrt h0 (by linarith), (sqrt_le_sqrt small).trans_eq (sqrt_sq (by positivity))]
