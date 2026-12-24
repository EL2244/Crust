import EKEM.FourCodes.Search
import EKEM.FourCodes.Experiment

/-! # A gap between two rates (Section 12.3, Step 1)

The rates `p₀, u₁, w₁, p₁, u₂, w₂, p₂` fall from `δ²` to almost nothing, so two neighbours are far apart. Each pair of
neighbours is the rate of one experiment at a target and its rate at the wrong guesses. A round of the search is a batch
of about `1 / (1024 δ²)` experiments, so that its probabilities do not depend on `δ`. -/

noncomputable section
namespace EKEM.Search

variable {p : Fin 3 → ℝ} {u w : Fin 2 → ℝ} {δ ω ρ : ℝ}

def chain (p : Fin 3 → ℝ) (u w : Fin 2 → ℝ) : Fin 7 → ℝ := ![p 0, u 0, w 0, p 1, u 1, w 1, p 2]

theorem exists_gap (large : δ ^ 2 ≤ p 0) (small : p 2 ≤ δ ^ 2 / 2 ^ 20) (u w : Fin 2 → ℝ) : ∃ l : Fin 6,
    (threshold l.castSucc * δ) ^ 2 ≤ chain p u w l.castSucc ∧ chain p u w l.succ ≤ (threshold l.succ * δ) ^ 2 := by
  by_contra! no
  have above (l : Fin 7) : (threshold l * δ) ^ 2 ≤ chain p u w l :=
    Fin.induction (show (1 * δ) ^ 2 ≤ p 0 by rwa [one_mul]) (fun l ih => (no l ih).le) l
  have : (0.001 * δ) ^ 2 < p 2 := no 5 (above _)
  nlinarith [sq_nonneg δ]

/-- The experiment `(ν, β)` for the gap `l`. -/
def side (l : Fin 6) : Fin 2 := if l < 3 then 0 else 1
@[inherit_doc side] def addsEntry (l : Fin 6) : Fin 2 := if l.val % 3 = 0 then 0 else 1

theorem rate_target (l : Fin 6) (μ : Mask (n + 1)) (i) :
    rate p u w (side l) (addsEntry l) μ (i, μ.perm i, μ.negates i ^^ decide (l.val % 3 = 1)) =
      chain p u w (if l.val % 3 = 2 then l.succ else l.castSucc) := by
  rw [rate, ite_eq_left rfl]
  dsimp only
  fin_cases l <;> cases μ.negates i <;> rfl

theorem rate_wrong (l : Fin 6) {μ : Mask (n + 1)} {i} {g : Image} (h : g.1 ≠ μ.perm i) :
    rate p u w (side l) (addsEntry l) μ (i, g) = chain p u w (if l.val % 3 = 2 then l.castSucc else l.succ) := by
  rw [rate, ite_eq_right h.symm]
  fin_cases l <;> rfl

/-! ## Most instances are typical -/

/-- The square root of `ω` is within about `0.002 δ` of that of `ρ`. -/
def Near (δ ω ρ : ℝ) : Prop := (ω - ρ) ^ 2 ≤ (0.002 * δ) ^ 2 * (ρ + (0.002 * δ) ^ 2)

/-- Chebyshev's inequality. -/
theorem pr_not_near {α : Type} {μ : Law α} {ω : α → ℝ} (hδ : 1 / 2 ^ 181 ≤ δ ^ 2) (hρ : 0 ≤ ρ) {ε : ℝ}
    (hε : ε ≤ 1 / (2 ^ 256) ^ 2) (h : (μ.ex fun a => (ω a - ρ) ^ 2) ≤ 1.1 / 37 ^ 44 * ρ + ε) :
    (μ.pr fun a => ¬ Near δ (ω a) ρ) ≤ 0.86 / 10 ^ 9 := by
  have pos : 0 < (0.002 * δ) ^ 2 := by linarith
  simp only [Near, not_le]
  refine (μ.pr_gt_le (fun _ => sq_nonneg _) (by positivity)).trans ((div_le_iff₀ (by positivity)).2 (h.trans ?_))
  linarith [mul_le_mul_of_nonneg_right hδ hρ, pow_le_pow_left₀ (by positivity) hδ 2]

theorem Near.abs_le (h : Near δ ω (ρ ^ 2)) (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ) : |ω - ρ ^ 2| ≤ 0.002 * δ * (ρ + 0.002 * δ) :=
  abs_le_of_sq_le_sq (h.trans (by nlinarith [mul_nonneg (pow_nonneg hδ 3) hρ])) (by positivity)

theorem threshold_bounds (l : Fin 6) : 0.2 ≤ threshold l.castSucc ∧ threshold l.castSucc ≤ 1 ∧ 0 ≤
    threshold l.succ := by
  fin_cases l <;> simp [threshold] <;> norm_num

/-! ## Batches -/

/-- Whether any of `b` independent trials accepts. -/
def batch (b : ℕ) (trial : Law Bool) : Law Bool := Law.steps (.pure false) (fun any => trial.map (any || ·)) b

theorem mass_batch (b : ℕ) (trial : Law Bool) : (batch b trial).mass true = 1 - (1 - trial.mass true) ^ b := by
  induction b with
  | zero => simp [batch, Law.mass_pure]
  | succ b ih =>
    rw [batch, Law.steps_succ, Law.mass_bind, ex_bool, ← batch, ih]
    simp [Law.mass_pure]
    ring

def batchSize (δ : ℝ) : ℕ := ⌊1 / 1024 / δ ^ 2⌋₊

theorem batchSize_bounds (pos : 0 < δ) (small : δ ≤ 1 / 2 ^ 10) :
    batchSize δ * δ ^ 2 ≤ 1 / 1024 ∧ 1023 / 2 ^ 20 ≤ batchSize δ * δ ^ 2 ∧ 1024 ≤ batchSize δ := by
  have sq := pow_le_pow_left₀ pos.le small 2
  have lt : 1 / 1024 < (batchSize δ + 1) * δ ^ 2 := (div_lt_iff₀ (by positivity)).1 (Nat.lt_floor_add_one _)
  exact ⟨(le_div_iff₀ (by positivity)).1 (Nat.floor_le (by positivity)), by linarith,
    Nat.le_floor ((le_div_iff₀ (by positivity)).2 (by push_cast; linarith))⟩

variable {trial : Law Bool} {l : Fin 6} (pos : 0 < δ) (small : δ ≤ 1 / 2 ^ 10) (hρ : 0 ≤ ρ)
include pos small hρ

theorem Near.low (h : Near δ (trial.mass true) ρ) (le : ρ ≤ (threshold l.succ * δ) ^ 2) :
    Low l ((batch (batchSize δ) trial).mass true) := by
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 ≤ s ∧ s ^ 2 = ρ := ⟨√ρ, Real.sqrt_nonneg _, Real.sq_sqrt hρ⟩
  have le := le_of_sq_le_sq le (mul_nonneg (threshold_bounds l).2.2 pos.le)
  have one : trial.mass true ≤ (threshold l.succ * δ + 0.002 * δ) ^ 2 :=
    calc _ ≤ (s + 0.002 * δ) ^ 2 := by linarith [le_of_abs_le (h.abs_le pos.le hs), mul_nonneg pos.le hs]
      _ ≤ _ := by gcongr
  rw [Low, mass_batch]
  linarith [Real.one_sub_mul_le_one_sub_pow ((trial.mass_le_one true).trans one_le_two) (batchSize δ),
    mul_le_mul_of_nonneg_left one (batchSize δ).cast_nonneg,
    mul_le_mul_of_nonneg_left (batchSize_bounds pos small).1 (sq_nonneg (threshold l.succ + 0.002))]

theorem Near.high (h : Near δ (trial.mass true) ρ) (le : (threshold l.castSucc * δ) ^ 2 ≤ ρ) :
    High l ((batch (batchSize δ) trial).mass true) := by
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 ≤ s ∧ s ^ 2 = ρ := ⟨√ρ, Real.sqrt_nonneg _, Real.sq_sqrt hρ⟩
  obtain ⟨lower, upper, -⟩ := threshold_bounds l
  rw [High, mass_batch]
  generalize threshold l.castSucc = c at *
  have le := le_of_sq_le_sq le hs
  have far := mul_le_mul_of_nonneg_right lower pos.le
  have one : (c * δ - 0.002 * δ) ^ 2 ≤ trial.mass true :=
    calc _ ≤ (s - 0.002 * δ) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      _ ≤ _ := by nlinarith [neg_le_of_abs_le (h.abs_le pos.le hs), mul_le_mul_of_nonneg_left (far.trans le) pos.le]
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (c - 0.002) ^ 2 * (1023 / 2 ^ 20) := ⟨_, rfl⟩
  have nonneg : 0 ≤ x := by rw [hx]; positivity
  have mean : x ≤ batchSize δ * trial.mass true := by
    linarith [mul_le_mul_of_nonneg_left one (batchSize δ).cast_nonneg,
      mul_le_mul_of_nonneg_left (batchSize_bounds pos small).2.1 (sq_nonneg (c - 0.002))]
  have tiny : x ≤ 1 / 1024 := by nlinarith
  have miss : (1 - trial.mass true) ^ batchSize δ ≤ 1 + -x + (-x) ^ 2 :=
    (Real.one_sub_pow_le_exp_neg_mul (trial.mass_le_one true) _).trans <|
      (Real.exp_le_exp.2 (by linarith)).trans (Real.exp_le_one_add_add_sq (x := -x) (by linarith))
  nlinarith [mul_le_mul_of_nonneg_left tiny nonneg]

end EKEM.Search
