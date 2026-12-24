import PlantedClique.TensorPca.Precision.Rounding
import Shared.Probability.Sampling

/-!
# A machine can sample a rounded Gaussian

The paper uses the formula of Box and Muller. We use rejection sampling, which needs no change of variables. The machine
draws uniform points `x` of a fine grid, keeps each with probability exp(-x²/2), and rounds the first one that it keeps.
The probability of each outcome is then a ratio of two Riemann sums, which is close to the Gaussian integral that it
should be. The result is `papprox_roundedGaussian`.
-/

noncomputable section

namespace PlantedClique.Pca

open Complexity Cryptography Finset MeasureTheory Real
open scoped NNReal

/-! ## Gaussian integrals as sums over a grid -/

/-- The error of a Riemann sum. -/
private theorem abs_sum_sub_integral_le {h : ℝ → ℝ} {L : ℝ≥0} {δ : ℝ} (lipschitz : LipschitzWith L h) (hδ : 0 ≤ δ)
    (a : ℝ) (N : ℕ) : |δ * ∑ j ∈ range N, h (a + j * δ) - ∫ x in a..a + N * δ, h x| ≤ N * (L * δ * δ) := by
  have integrable := lipschitz.continuous.intervalIntegrable (μ := volume)
  have term (b : ℝ) : |δ * h b - ∫ x in b..b + δ, h x| ≤ L * δ * δ := by
    have near (x) (hx : x ∈ Set.uIoc b (b + δ)) : ‖h b - h x‖ ≤ L * δ :=
      lipschitz.norm_sub_le_of_le (by grind [norm_eq_abs])
    simpa [integrable, abs_of_nonneg hδ] using intervalIntegral.norm_integral_le_of_norm_le_const near
  have split : ∑ j ∈ range N, ∫ x in a + j * δ..a + j * δ + δ, h x = ∫ x in a..a + N * δ, h x := by
    simpa [add_mul, add_assoc] using
      intervalIntegral.sum_integral_adjacent_intervals (a := fun j : ℕ => a + j * δ) fun _ _ => integrable _ _
  grw [← split, mul_sum, ← sum_sub_distrib, abs_sum_le_sum_abs, term, sum_const, card_range, nsmul_eq_mul]

/-- The Gaussian density is Lipschitz. -/
private theorem lipschitzWith_normalPDF : LipschitzWith 1 normalPDF := by
  refine lipschitzWith_of_nnnorm_deriv_le (fun t => (hasDerivAt_normalPDF t).differentiableAt) fun t => ?_
  have linear : |t| ≤ exp (t ^ 2 / 2) := by linarith [add_one_le_exp (t ^ 2 / 2), sq_nonneg (|t| - 1), sq_abs t]
  rw [← NNReal.coe_le_one, (hasDerivAt_normalPDF t).deriv]
  calc |-t * normalPDF t| = |t| * (exp (-t ^ 2 / 2) / √(2 * π)) := by
        rw [abs_mul, abs_neg, abs_of_pos (normalPDF_pos t), normalPDF_def]
    _ ≤ exp (t ^ 2 / 2) * (exp (-t ^ 2 / 2) / 1) := by gcongr; linarith [two_le_sqrt_two_pi]
    _ = 1 := by simp [← exp_add, neg_div]

section

variable {ψ : ℝ → ℝ} {L : ℝ≥0}

/-- So is its product with a bounded Lipschitz function. -/
private theorem lipschitzWith_normalPDF_mul (bounded : ∀ x, |ψ x| ≤ 1) (lipschitz : LipschitzWith L ψ) :
    LipschitzWith (L + 1) fun x => normalPDF x * ψ x := .of_dist_le_mul fun x y => by
  have density : |normalPDF x| ≤ 1 := by linarith [abs_of_pos (normalPDF_pos x), normalPDF_le_half x]
  calc _ = |normalPDF x * (ψ x - ψ y) + ψ y * (normalPDF x - normalPDF y)| := congrArg abs (by ring)
    _ ≤ 1 * dist (ψ x) (ψ y) + 1 * dist (normalPDF x) (normalPDF y) := by
        grw [abs_add_le, abs_mul, abs_mul, density, bounded y, dist_eq, dist_eq]
    _ ≤ _ := by grw [lipschitz.dist_le_mul, lipschitzWith_normalPDF.dist_le_mul]; simp [add_mul]

/-- The error of cutting off the tails. -/
private theorem abs_truncated_sub_integral_le (measurable : Measurable ψ) (bounded : ∀ x, |ψ x| ≤ 1) {B : ℝ}
    (nonneg : 0 ≤ B) : |(∫ x in -B..B, normalPDF x * ψ x) - ∫ x, ψ x ∂stdNormal| ≤ exp (-B ^ 2 / 2) := by
  have inside : ∫ x in -B..B, normalPDF x * ψ x = ∫ x in Set.Ioc (-B) B, ψ x ∂stdNormal := by
    simp only [intervalIntegral.integral_of_le (neg_le_self nonneg), ← integral_indicator measurableSet_Ioc,
      integral_stdNormal (measurable.indicator measurableSet_Ioc), Set.indicator_mul_right]
  rw [inside, abs_sub_comm, ← norm_eq_abs]
  calc _ ≤ stdNormal.real (Set.Ioc (-B) B)ᶜ * 1 :=
        norm_integral_sub_setIntegral_le (.of_forall bounded) measurableSet_Ioc (.of_bounded measurable bounded)
    _ ≤ stdNormal.real {x | B ≤ |x|} := (mul_one _).trans_le (measureReal_mono (by grind))
    _ ≤ exp (-B ^ 2 / 2) := stdNormal_abs_ge_le nonneg

/-- The point number `u` of a grid of `2 ^ b` points between `-B` and `B`. -/
def gridPoint (B : ℕ) {b : ℕ} (u : Str b) : ℝ := -B + num u * (2 * B / 2 ^ b)

theorem gridPoint_sq_le (B : ℕ) {b : ℕ} (u : Str b) : gridPoint B u ^ 2 ≤ B ^ 2 := by
  have low : (0 : ℝ) ≤ num u * (2 * B / 2 ^ b) := by positivity
  have high : (num u * (2 * B / 2 ^ b) : ℝ) ≤ 2 ^ b * (2 * B / 2 ^ b) := by gcongr; exact_mod_cast (num_lt u).le
  rw [mul_div_cancel₀ _ (by positivity)] at high
  rw [gridPoint]
  exact sq_le_sq' (by linarith) (by linarith)

/-- The sum over the grid that stands for the mean of `ψ` at a standard Gaussian. -/
def gridMean (B b : ℕ) (ψ : ℝ → ℝ) : ℝ :=
  2 * B * (unif (Str b)).ex fun u => normalPDF (gridPoint B u) * ψ (gridPoint B u)

/-- This sum differs from the true mean by the error of a Riemann sum and that of cutting off the tails. -/
theorem abs_gridMean_sub_le (bounded : ∀ x, |ψ x| ≤ 1) (lipschitz : LipschitzWith L ψ) (B b : ℕ) :
    |gridMean B b ψ - ∫ x, ψ x ∂stdNormal| ≤ (L + 1) * (2 * B) ^ 2 / 2 ^ b + exp (-B ^ 2 / 2) := by
  have riemann := abs_sum_sub_integral_le (δ := 2 * B / 2 ^ b) (lipschitzWith_normalPDF_mul bounded lipschitz)
    (by positivity) (-B) (2 ^ b)
  have tails := abs_truncated_sub_integral_le lipschitz.continuous.measurable bounded B.cast_nonneg
  rw [show (-B + (2 ^ b : ℕ) * (2 * B / 2 ^ b) : ℝ) = B by push_cast; field_simp; ring, sum_range,
    ← (binEquiv b).symm.sum_comp] at riemann
  rw [gridMean, ex_unif, show (Fintype.card (Str b) : ℝ) = 2 ^ b by simp, ← mul_div_assoc, mul_div_right_comm]
  exact (abs_sub_le _ _ _).trans (add_le_add (riemann.trans_eq (by push_cast; field_simp)) tails)

/-- A grid between `-B` and `B` whose points have this many bits is fine enough for roundings to `S` places. -/
def gridBits (S B : ℕ) : ℕ := S + 1 + 3 * B

/-- On that grid both errors are at most `1 / 2 ^ B`. -/
theorem abs_gridMean_sub_le_pow {S B : ℕ} (bounded : ∀ x, |ψ x| ≤ 1) (lipschitz : LipschitzWith (2 ^ S) ψ)
    (hB : 2 ≤ B) : |gridMean B (gridBits S B) ψ - ∫ x, ψ x ∂stdNormal| ≤ 2 / 2 ^ B := by
  have two : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have linear : (2 * B : ℝ) ≤ 2 ^ B := by exact_mod_cast Nat.mul_le_pow (by omega) B
  have one : (1 : ℝ) ≤ 2 ^ S := one_le_pow₀ one_le_two
  calc _ ≤ (2 ^ S + 1) * (2 * B) ^ 2 / 2 ^ (S + 1 + 3 * B) + exp (-B ^ 2 / 2) :=
        abs_gridMean_sub_le bounded lipschitz B _
    _ ≤ (2 ^ S + 2 ^ S) * (2 ^ B) ^ 2 / 2 ^ (S + 1 + 3 * B) + exp (-B) := by gcongr; nlinarith only [two]
    _ = 1 / 2 ^ B + 1 / exp 1 ^ B := by rw [exp_one_pow, exp_neg]; field_simp; ring
    _ ≤ 1 / 2 ^ B + 1 / 2 ^ B := by grw [← exp_one_gt_two]
    _ = _ := by ring

theorem abs_gridMean_one_sub_le (S : ℕ) {B : ℕ} (hB : 2 ≤ B) :
    |gridMean B (gridBits S B) (fun _ => 1) - 1| ≤ 2 / 2 ^ B := by
  simpa using abs_gridMean_sub_le_pow (S := S) (by simp) (.const' (1 : ℝ)) hB

end

/-! ## Rejection sampling -/

/-- One trial: a uniform point of the grid, and whether it is kept. -/
def trial (B b : ℕ) : Law (Str b × Bool) :=
  (unif (Str b)).bind fun u => (coin (exp (-gridPoint B u ^ 2 / 2))).map fun keep => (u, keep)

/-- Up to a constant factor, the mean over the kept points is the sum over the grid. -/
theorem ex_kept (B b : ℕ) (ψ : ℝ → ℝ) :
    2 * B * (trial B b).pr (·.2 = true) * ((trial B b).cond (·.2 = true)).ex (fun p => ψ (gridPoint B p.1))
      = √(2 * π) * gridMean B b ψ := by
  have likelihood (x : ℝ) : exp (-x ^ 2 / 2) ≤ 1 := exp_le_one_iff.2 (by linarith [sq_nonneg x])
  rw [mul_assoc, Law.pr_mul_ex_cond, gridMean, mul_left_comm, ← Law.ex_const_mul _ √(2 * π)]
  refine congrArg _ (Law.ex_congr (unif _) fun u => ?_)
  rw [Law.ex_map, ex_coin (exp_pos _).le (likelihood _), normalPDF_def, ← mul_assoc,
    mul_div_cancel₀ _ (by positivity)]
  simp

theorem pr_kept (B b : ℕ) : 2 * B * (trial B b).pr (·.2 = true) = √(2 * π) * gridMean B b fun _ => 1 := by
  simpa only [Law.ex_const, mul_one] using ex_kept B b fun _ => 1

/-- A trial succeeds with probability at least `1 / (2 B)`. -/
theorem trial_succeeds (S : ℕ) {B : ℕ} (hB : 2 ≤ B) : 1 ≤ (2 * B : ℕ) * (trial B (gridBits S B)).pr (·.2 = true) := by
  have small : (2 / 2 ^ B : ℝ) ≤ 2 / 2 ^ 2 := by gcongr; exact one_le_two
  have half : 1 / 2 ≤ gridMean B (gridBits S B) fun _ => 1 := by linarith [(abs_le.1 (abs_gridMean_one_sub_le S hB)).1]
  grw [Nat.cast_mul, Nat.cast_two, pr_kept, ← half, ← two_le_sqrt_two_pi]
  norm_num

/-- A standard Gaussian, rounded at random. -/
def roundedNormal (S : ℕ) : Law (Fin (2 * S + 1) → Bool) := Random.mixture ⟨stdNormal, inferInstance⟩ (roundEntry S)

/-- A kept point, rounded at random. -/
def roundedKept (S B : ℕ) : Law (Fin (2 * S + 1) → Bool) :=
  ((trial B (gridBits S B)).cond (·.2 = true)).bind fun p => roundEntry S (gridPoint B p.1)

/-- The rounding of a kept point has nearly the right law. -/
theorem close_roundedNormal (S : ℕ) {B : ℕ} (hB : 2 ≤ B) :
    Close (2 * (2 / 2 ^ B)) (roundedKept S B) (roundedNormal S) := by
  refine close_of_pr_le fun E => ?_
  -- The probability of `E` is a ratio of two sums over the grid.
  have ratio : gridMean B (gridBits S B) (fun _ => 1) * (roundedKept S B).pr E
      = gridMean B (gridBits S B) fun x => (roundEntry S x).pr E := by
    have kept := ex_kept B (gridBits S B) fun x => (roundEntry S x).pr E
    rwa [pr_kept, mul_assoc, mul_right_inj' (by positivity), ← Law.pr_bind] at kept
  -- The numerator is nearly the right probability, and the denominator is nearly 1.
  have right : (roundedNormal S).pr E = ∫ x, (roundEntry S x).pr E ∂stdNormal :=
    Random.ex_mixture_of_measurable _ (measurable_roundEntry S) _
  have numerator := abs_gridMean_sub_le_pow (ψ := fun x => (roundEntry S x).pr E)
    (fun _ => (abs_of_nonneg (Law.pr_nonneg _ _)).trans_le (Law.pr_le_one _ _))
    (.of_dist_le_mul (close_roundEntry S · · E)) hB
  rw [← ratio, ← right] at numerator
  have denominator := (abs_le.1 (abs_gridMean_one_sub_le S hB)).1
  linarith [le_of_abs_le numerator, mul_le_mul_of_nonneg_right denominator ((roundedKept S B).pr_nonneg E),
    mul_le_of_le_one_right (by positivity : (0 : ℝ) ≤ 2 / 2 ^ B) ((roundedKept S B).pr_le_one E)]

/-- Independent standard Gaussians, rounded at random. -/
def roundedGaussian (S : ℕ) (I : Type) [Fintype I] : Law (Digits S I) := (gaussian I).mixture (rounded S)

/-! ## The machine -/

variable {α : Type} {e : α → Tree} {X I : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (I a)] [∀ a, Fintype (I a)]
  {S N : α → ℕ}

/-- The exponential series converges quickly at small numbers. -/
private theorem abs_series_sub_exp_le {x : ℝ} (small : |x| ≤ 1 / 2) (k : ℕ) :
    |∑ j ∈ range (k + 1), x ^ j / j.factorial - exp x| ≤ 1 / 2 ^ k := by
  have rest : ((k + 1).succ / ((k + 1).factorial * (k + 1 : ℕ)) : ℝ) ≤ 2 := by
    refine div_le_of_le_mul₀ (by positivity) zero_le_two ?_
    have := Nat.le_mul_of_pos_left (k + 1) (k + 1).factorial_pos
    exact_mod_cast (by omega : (k + 1).succ ≤ 2 * ((k + 1).factorial * (k + 1)))
  rw [abs_sub_comm]
  calc _ ≤ (1 / 2 : ℝ) ^ (k + 1) * 2 := (exp_bound (by linarith) k.succ_pos).trans (by gcongr)
    _ = _ := by rw [one_div_pow]; ring

/-- A machine can compute the exponential of a polynomially bounded number. It sums the series at a fraction of that
number, where it converges quickly, and raises the result to a power. -/
theorem realTime_exp {x : α → ℝ} (hx : RealTime e x) (hN : PTime e N) (bounded : ∀ a, |x a| ≤ N a) :
    RealTime e fun a => exp (x a) := by
  have small (a : α) : |x a / (2 * N a + 1 : ℕ)| ≤ 1 / 2 := by
    rw [abs_div, Nat.abs_cast, div_le_iff₀ (by positivity)]
    push_cast
    linarith [bounded a]
  have root : RealTime e fun a => exp (x a / (2 * N a + 1 : ℕ)) :=
    .of_limit (y := fun a k => ∑ j ∈ range (k + 1), (x a / (2 * N a + 1 : ℕ)) ^ j / j.factorial) (by polytime)
      fun a k => abs_series_sub_exp_le (small a) k
  refine (root.pow (k := fun a => 2 * N a + 1) (by polytime)).congr fun a => ?_
  rw [← exp_nat_mul, mul_div_cancel₀ _ (by positivity)]

/-- A machine can condition on an event of probability at least `1 / N`, by trying many times. -/
theorem papprox_cond {μ : ∀ a, Law (X a)} {E : ∀ a, X a → Prop} (hμ : PApprox e μ)
    (hE : PDec (ext e X) fun p => E p.1 p.2) (hN : PTime e N) (often : ∀ a, 1 ≤ N a * (μ a).pr (E a)) :
    PApprox e fun a => (μ a).cond (E a) := by
  classical
  -- It takes the first success among `N k` samples, or one more sample if there is none.
  refine papprox_of_limit (ν := fun a k => (μ a).bind fun default =>
    ((μ a).iid (Fin (N a * k))).map fun x => ((List.ofFn x).find? (E a ·)).getD default) (by polytime) fun a k => ?_
  rw [← (μ a).bind_const ((μ a).cond (E a))]
  refine .bind _ fun default => ((μ a).close_iid_find? (E a) _ default).mono ?_
  -- Any `N` of the samples all fail with probability at most 1/2.
  rw [pow_mul, ← one_div_pow]
  refine pow_le_pow_left₀ (pow_nonneg (sub_nonneg.2 (Law.pr_le_one _ _)) _) ?_ k
  calc _ ≤ exp (-1) := (one_sub_pow_le_exp_neg_mul (Law.pr_le_one _ _) _).trans (exp_le_exp.2 (by linarith [often a]))
    _ ≤ 1 / 2 := exp_neg_one_lt_half.le

/-- A machine can carry out one trial. -/
theorem papprox_trial (hN : PTime e N) (hS : PTime e S) : PApprox e fun a => trial (N a) (S a) := by
  have weight : RealTime (ext e fun a => Str (S a)) fun p => exp (-gridPoint (N p.1) p.2 ^ 2 / 2) := by
    refine realTime_exp (N := fun p => N p.1 * N p.1) (by polytime) (by polytime) fun ⟨a, u⟩ => ?_
    have square := gridPoint_sq_le (N a) u
    push_cast
    exact abs_le.2 ⟨by linarith [sq_nonneg (N a : ℝ)], by linarith [sq_nonneg (gridPoint (N a) u)]⟩
  polytime

/-- For a statistical distance of `1 / 2 ^ k`, the machine uses the grid with `B = k + 2`. -/
@[ptime] theorem papprox_roundedNormal (hS : PTime e S) : PApprox e fun a => roundedNormal (S a) := by
  have kept := papprox_cond (e := ext e fun _ => ℕ) (papprox_trial (by polytime) (by polytime)) (by polytime)
    (by polytime) fun p => trial_succeeds (S p.1) (Nat.le_add_left 2 p.2)
  exact papprox_of_limit (kept.bind (by polytime)) fun a k =>
    (close_roundedNormal (S a) (Nat.le_add_left 2 k)).mono (le_of_eq (by ring))

/-- A machine can sample an array of rounded Gaussians, one entry at a time. -/
@[ptime] theorem papprox_roundedGaussian (hS : PTime e S) (hI : Listed e I) :
    PApprox e fun a => roundedGaussian (S a) (I a) :=
  PApprox.congr (ν := fun a => ((roundedNormal (S a)).iid (I a)).map Function.uncurry) (by polytime) fun _ =>
    (Random.mixture_map _ _).trans (congrArg (Law.map · _) (Random.pi_mixture fun _ => ⟨stdNormal, inferInstance⟩))

end PlantedClique.Pca
