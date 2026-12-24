import FunctionInversion.Selection
import FunctionInversion.Verifier.Soundness
import Shared.Probability.Divergence.KullbackLeibler

/-!
# The real experiment, and what it costs to describe

In the *real* experiment, the function is a uniform admissible one and the witness comes from the selection process. In
the *ideal* one, the function is uniform and the witness is guessed. The divergence between them has two parts: `D` for
the function being admissible, and about `10 log P` for each selected point. This one bound serves both in Lemma 8.1 and
in the proof of Proposition 5.2. Logarithms here are natural, and divergences are in nats.
-/

noncomputable section
namespace FunctionInversion
open Finset Real

/-! ## Two facts on divergence -/

/-- If `ν` describes each outcome at the given cost, then the divergence is at most the expected cost. -/
theorem klAtMost_of_cost {α : Type} {μ ν : Law α} {cost : α → ℝ} (h : ∀ a ∈ μ.support, exp (-cost a) ≤ ν.mass a) :
    KLAtMost μ ν (μ.ex cost) := by
  have pos a ha : 0 < ν.mass a := (exp_pos _).trans_le (h a ha)
  refine ⟨fun a ha => Law.mem_support_iff_pos.2 (pos a ha), μ.ex_mono_support fun a ha => ?_⟩
  rw [log_div (Law.mass_pos ha).ne' (pos a ha).ne']
  linarith only [log_nonpos (μ.mass_nonneg a) (μ.mass_le_one a), (le_log_iff_exp_le (pos a ha)).2 (h a ha)]

/-- Costs add up along a process. -/
theorem klAtMost_process {α : Type} {next next' : List α → Law α} {cost : α → ℝ}
    (h : ∀ l, KLAtMost (next l) (next' l) ((next l).ex cost)) :
    ∀ r, KLAtMost (process next r) (process next' r) (𝐄 l ∼ process next r, (l.map cost).sum)
  | 0 => .refl _
  | r + 1 => by
    rw [ex_process_sum, sum_range_succ, ← ex_process_sum]
    exact (klAtMost_process h r).bind fun l _ => (h l).map _

variable [Parameters] [Setting] {r : ℕ}

/-! ## The two experiments -/

/-- A uniform admissible function. -/
def admissibleFunction : Law (U → Y) := (unif (U → Y)).cond Admissible

/-- The admissible functions have density `exp (-D)`. -/
def D : ℝ := -log admissibleDensity

/-- The first `r` rounds of the real experiment. -/
def real (r : ℕ) : Law ((U → Y) × List Round) := admissibleFunction.bind fun f => (selection f r).map (f, ·)

theorem lengths_nonempty : lengths.Nonempty := card_pos.1 (card_lengths ▸ pow_pos (NeZero.pos P) 4)

/-- A guess at one entry of the witness. The paper's guess is nonzero with the true probability `ν`; the fixed
probability `1 / P ^ 6` does as well. -/
def guess : Law ℕ :=
  (coin (1 / (P : ℝ) ^ 6)).bind fun selected => if selected then unifOn lengths lengths_nonempty else .pure 0

/-- The first `r` rounds of the ideal experiment. -/
def ideal (r : ℕ) : Law ((U → Y) × List Round) := (unif (U → Y)).prod (samples (blindRound fun _ => guess) r)

/-- The expected number of points selected in the first `r` rounds. -/
def J (r : ℕ) : ℝ := 𝐄 w ∼ real r, witnessSize w.2

/-- The expected number of points selected in the round after the first `r`. -/
def selectedIn (r : ℕ) : ℝ := 𝐄 w ∼ real r, 𝐄 R ∼ drawRound w.1 w.2, entryCount R.trials

theorem ex_real_succ (φ : (U → Y) × List Round → ℝ) :
    (real (r + 1)).ex φ = 𝐄 w ∼ real r, 𝐄 R ∼ drawRound w.1 w.2, φ (w.1, R :: w.2) := rfl

theorem of_mem_real (some : 0 < admissibleDensity) {w : (U → Y) × List Round} (hw : w ∈ (real r).support) :
    Admissible w.1 ∧ w.2.length = r := by
  simp only [real, Law.mem_support_bind, Law.mem_support_map] at hw
  obtain ⟨f, hf, Z, hZ, rfl⟩ := hw
  exact ⟨((Law.mem_support_cond some).1 hf).2, length_of_mem_process hZ⟩

/-! ## The number of selected points -/

theorem J_zero : J 0 = 0 := by simp [J, real, witnessSize]

theorem J_succ : J (r + 1) = J r + selectedIn r := by
  simp only [J, selectedIn, ex_real_succ, witnessSize, List.map_cons, List.sum_cons, Law.ex_add, Law.ex_const, add_comm]

theorem selectedIn_eq : selectedIn r = k * 𝐄 f ∼ admissibleFunction, 𝐄 Z ∼ selection f r,
    𝐄 e : Location, Pr[τ ∼ drawTrial f (usable f Z) e | τ.entry ≠ 0] := by
  simp only [selectedIn, real, drawRound, Law.ex_bind, Law.ex_map, entryCount, ex_samples_sum, Law.ex_const_mul, ex_ind]

theorem le_selectedIn (some : 0 < admissibleDensity) (hr : r < roundCount) :
    k * (η / (16 * (P : ℝ) ^ 5)) ≤ selectedIn r := by
  rw [selectedIn_eq]
  exact mul_le_mul_of_nonneg_left
    (Law.const_le_ex_support _ fun f hf => selection_rate ((Law.mem_support_cond some).1 hf).2 hr) k_pos.le

/-- **Equation (8.2).** On average, a trial selects at least `η / (16 P ^ 5)` points. -/
theorem le_J (some : 0 < admissibleDensity) : ∀ r ≤ roundCount, r * k * (η / (16 * (P : ℝ) ^ 5)) ≤ J r
  | 0, _ => by simp [J_zero]
  | r + 1, hr => by
    rw [J_succ, Nat.cast_succ]
    linear_combination le_J some r (Nat.le_of_succ_le hr) + le_selectedIn some hr

theorem J_le : ∀ r, J r ≤ r * k
  | 0 => by simp [J_zero]
  | r + 1 => by
    rw [J_succ, selectedIn_eq, Nat.cast_succ, add_one_mul]
    exact add_le_add (J_le r) <| mul_le_of_le_one_right k_pos.le <|
      Law.ex_le_const _ fun _ => Law.ex_le_const _ fun _ => Law.ex_le_const _ fun _ => Law.pr_le_one _ _

/-! ## The cost of the witness -/

theorem guess_short : ∀ l ∈ guess.support, l ≤ L := fun l hl => by
  obtain ⟨_ | _, -, h⟩ := Law.mem_support_bind.1 hl
  · simp_all
  · exact (pos_and_le_of_mem_lengths (by simpa using h)).2

/-- The cost of describing an entry of the witness. -/
def entryCost (l : ℕ) : ℝ := 10 * log P * 𝟙[l ≠ 0] + 2 / (P : ℝ) ^ 6

theorem le_mass_guess {l : ℕ} (allowed : l ≠ 0 → l ∈ lengths) : exp (-entryCost l) ≤ guess.mass l := by
  have P0 := P_pos
  have pos : 0 < 1 / (P : ℝ) ^ 6 := by positivity
  have small : 1 / (P : ℝ) ^ 6 ≤ 1 / 2 := one_div_le_one_div_of_le two_pos
    (by simpa using mul_pow_le_pow (c := 2) (a := 0) (b := 6) (by norm_num) (by norm_num))
  rw [guess, Law.mass_bind, ex_coin pos.le (by linarith), entryCost, div_eq_mul_one_div 2]
  simp only [ite_true, Bool.false_eq_true, ite_false, mass_unifOn, Law.mass_pure]
  obtain rfl | nonzero := eq_or_ne l 0
  · rw [ite_eq_right fun h => (pos_and_le_of_mem_lengths h).1.ne rfl, ite_eq_left rfl, ind_neg (by simp), exp_neg,
      inv_le_iff_one_le_mul₀ (exp_pos _), mul_zero, zero_add]
    generalize 1 / (P : ℝ) ^ 6 = ν at pos small
    simp only [mul_zero, zero_add, mul_one]
    nlinarith only [add_one_le_exp (2 * ν), pos, small]
  · rw [ite_eq_left (allowed nonzero), ite_eq_right nonzero.symm, ind_pos nonzero, card_lengths]
    calc exp (-(10 * log P * 1 + 2 * (1 / (P : ℝ) ^ 6))) ≤ exp (-log ((P : ℝ) ^ 10)) :=
          exp_le_exp.2 (by rw [log_pow]; push_cast; linarith only [pos])
      _ = _ := by rw [exp_neg, exp_log (by positivity)]; push_cast; field_simp; ring

theorem trial_divergence (f : U → Y) (q : U → ℝ) (e : Location) :
    KLAtMost (drawTrial f q e) (blindTrial guess) (𝐄 τ ∼ drawTrial f q e, entryCost τ.entry) := by
  refine ((KLAtMost.refl _).bind fun s _ => .map (klAtMost_of_cost fun l hl => le_mass_guess fun nonzero => ?_) _).mono
    (zero_add _).le
  unfold drawEntry at hl
  split at hl
  next u hu =>
    obtain ⟨_ | _, -, rfl⟩ := Law.mem_support_map.1 hl
    exacts [absurd rfl nonzero, ℓ_mem_lengths ((candidate_eq_some f).1 hu).2.1]
  next => exact absurd (by simpa using hl) nonzero

theorem round_divergence (f : U → Y) (Z : List Round) : KLAtMost (drawRound f Z) (blindRound fun _ => guess)
    (𝐄 R ∼ drawRound f Z, (10 * log P * entryCount R.trials + 2 * k / (P : ℝ) ^ 6)) := by
  refine ((KLAtMost.refl _).bind fun e _ => (klAtMost_process (fun _ => trial_divergence f _ e) k).map _).mono ?_
  simp only [drawRound, Law.ex_bind, Law.ex_map, zero_add]
  refine Law.ex_mono _ fun e => le_of_eq ?_
  simp only [entryCount, ex_samples_sum, entryCost, Law.ex_add, Law.ex_const_mul, Law.ex_const]
  ring

/-- **The real experiment costs `D` for the function, and about `10 log P` for each selected point.** -/
theorem real_divergence (some : 0 < admissibleDensity) (r : ℕ) :
    KLAtMost (real r) (ideal r) (D + (10 * log P * J r + 2 * (r * k) / (P : ℝ) ^ 6)) := by
  refine ((KLAtMost.of_cond some).bind fun f _ => (klAtMost_process (round_divergence f) r).map _).mono
    (add_le_add le_rfl (le_of_eq ?_))
  simp only [J, real, admissibleFunction, witnessSize, Law.ex_bind, Law.ex_map, ex_process_sum, Law.ex_add,
    Law.ex_const_mul, Law.ex_const, sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
  ring

/-! ## The earlier rounds reveal little -/

/-- **Equation (8.1).** There are admissible functions, and `D` is not already far larger than we want to prove. -/
structure NotTooRare : Prop where
  some : 0 < admissibleDensity
  D_le : D ≤ P * (n / L)

/-- Then the earlier rounds say little about the function: at most `P ^ 8` for each extra location. -/
theorem little_is_known (dense : NotTooRare) (hr : r ≤ roundCount) :
    KLAtMost (real r) (ideal r) ((P : ℝ) ^ 8 * m₀) := by
  refine (real_divergence dense.some r).mono ?_
  have := nine_le_log_P
  have trials := trials_so_far hr
  have log_sq : (10 * log P + 2) * log P ≤ P / 2 := by
    nlinarith only [this, log_P_sq_le, mul_le_of_le_one_left P_pos.le η_le_one]
  have linear : 4 * (P : ℝ) ^ 1 ≤ (P : ℝ) ^ 6 := mul_pow_le_pow (by norm_num) (by norm_num)
  calc D + (10 * log P * J r + 2 * (r * k) / (P : ℝ) ^ 6) ≤ P * (n / L) + (10 * log P * (r * k) + 2 * (r * k)) :=
        add_le_add dense.D_le (add_le_add (mul_le_mul_of_nonneg_left (J_le r) (by positivity))
          (div_le_self (by positivity) (one_le_pow₀ one_le_P)))
    _ ≤ P * (n / L) + (10 * log P + 2) * (n * (P : ℝ) ^ 5 * log P / (2 * L)) := by rw [← add_mul]; gcongr
    _ = n / L * (P + (10 * log P + 2) * log P * (P : ℝ) ^ 5 / 2) := by ring
    _ ≤ 2 * m₀ * (P : ℝ) ^ 2 * ((P : ℝ) ^ 6 / 2) :=
        mul_le_mul ((div_le_iff₀ L_pos).2 (by linarith only [le_m₀]))
          (by linarith only [linear, mul_le_mul_of_nonneg_right log_sq (pow_pos P_pos 5).le])
          (by positivity) (by positivity)
    _ = (P : ℝ) ^ 8 * m₀ := by ring

end FunctionInversion
