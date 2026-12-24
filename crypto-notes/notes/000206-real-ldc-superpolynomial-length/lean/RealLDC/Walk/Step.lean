import RealLDC.Partitions
import Shared.LinearAlgebra.Logb
import Shared.LinearAlgebra.Numerical
import Shared.LinearAlgebra.Sums

/-!
# One step of the walk (Lemma 6.2)

Expansion is a statement about sets. It passes to densities by cutting them into level sets. The paper integrates over
all levels. Here the levels are the powers of two, which gives the same bound.
-/

noncomputable section

namespace RealLDC

open Finset Real

variable {E : Type} {μ : Law E} {f g : E → ℝ} {κ : ℝ}

/-- `f` is the density of a probability distribution with respect to `μ`. -/
structure IsDensity (μ : Law E) (f : E → ℝ) : Prop where
  nonneg : ∀ σ, 0 ≤ f σ
  ex_eq : μ.ex f = 1

/-- The mean square of a density, which measures how concentrated it is. -/
def concentration (μ : Law E) (f : E → ℝ) : ℝ := μ.ex fun σ => f σ ^ 2

theorem IsDensity.one_le_concentration (hf : IsDensity μ f) : 1 ≤ concentration μ f := by
  simpa [hf.ex_eq, concentration] using μ.ex_sq_le f

theorem IsDensity.concentration_pos (hf : IsDensity μ f) : 0 < concentration μ f :=
  one_pos.trans_le hf.one_le_concentration

/-! ## Level sets

A nonnegative function `f` is at most the sum of `2^i` over the levels `i ≥ 0` with `2^i ≤ f + 1`. Adding `1` makes levels
below `1` unnecessary.
-/

private theorem min_le_sum_levels (x : ℝ) (m : ℕ) :
    min x (2 ^ m - 1) ≤ ∑ i ∈ range m, if 2 ^ i ≤ x + 1 then (2 : ℝ) ^ i else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, pow_succ]
    split_ifs with h
    · rw [min_eq_right (by linarith)] at ih
      exact (min_le_right _ _).trans (by linarith)
    · rw [min_eq_left (by linarith)] at ih
      exact (min_le_left _ _).trans (by linarith)

/-- The mean of a product is bounded by the intersections of the level sets. -/
theorem exists_ex_mul_le_sum_levels [Fintype E] (μ : Law E) (hf : ∀ σ, 0 ≤ f σ) (hg : ∀ σ, 0 ≤ g σ) :
    ∃ m, (μ.ex fun σ => f σ * g σ) ≤
      ∑ i ∈ range m, ∑ j ∈ range m, 2 ^ i * 2 ^ j * μ.pr fun σ => 2 ^ i ≤ f σ + 1 ∧ 2 ^ j ≤ g σ + 1 := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (∑ σ, (f σ + g σ) + 1) (one_lt_two (α := ℝ))
  have le (σ) : f σ + g σ ≤ ∑ σ, (f σ + g σ) := single_le_sum (fun σ _ => add_nonneg (hf σ) (hg σ)) (mem_univ σ)
  have levels {x : ℝ} (h : x ≤ 2 ^ m - 1) := (le_min le_rfl h).trans (min_le_sum_levels x m)
  have lf (σ) := levels (x := f σ) (by linarith [le σ, hg σ])
  have lg (σ) := levels (x := g σ) (by linarith [le σ, hf σ])
  refine ⟨m, (μ.ex_mono fun σ => mul_le_mul (lf σ) (lg σ) (hg σ) ((hf σ).trans (lf σ))).trans_eq ?_⟩
  simp only [sum_mul_sum, Law.ex_sum, ite_zero_mul_ite_zero, Law.ex_ite]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- Markov's inequality, for the mean and the mean square together. -/
theorem IsDensity.pr_level_rpow_le (hf : IsDensity μ f) {s a b : ℝ} (hs : 0 < s) (ha : 0 < a) (hb : 0 < b) :
    (μ.pr fun σ => s ≤ f σ + 1) ^ (a + b) ≤ concentration μ f ^ a * (2 / s) ^ (2 * a + b) := by
  have hΛ := hf.concentration_pos
  have hP := μ.pr_nonneg fun σ => s ≤ f σ + 1
  have hy : 0 < 2 / s := by positivity
  have first : (μ.pr fun σ => s ≤ f σ + 1) ≤ 2 / s := by
    simpa only [Law.ex_add, hf.ex_eq, Law.ex_const, one_add_one_eq_two] using
      μ.pr_ge_le (φ := fun σ => f σ + 1) (fun σ => by linarith [hf.nonneg σ]) hs
  have second : (μ.pr fun σ => s ≤ f σ + 1) ≤ concentration μ f * (2 / s * (2 / s)) :=
    calc _ ≤ μ.pr fun σ => s ^ 2 / 2 ≤ f σ ^ 2 + 1 := μ.pr_mono fun σ h => by
          linarith [pow_le_pow_left₀ hs.le h 2, sq_nonneg (f σ - 1)]
      _ ≤ _ := μ.pr_ge_le (fun σ => by positivity) (by positivity)
      _ ≤ (concentration μ f + concentration μ f) / (s ^ 2 / 2) := by
          rw [Law.ex_add, Law.ex_const]
          exact div_le_div_of_nonneg_right (add_le_add le_rfl hf.one_le_concentration) (by positivity)
      _ = _ := by field_simp; ring
  calc _ ≤ (concentration μ f * (2 / s * (2 / s))) ^ a * (2 / s) ^ b := by
        rw [rpow_add' hP (add_pos ha hb).ne']
        exact mul_le_mul (rpow_le_rpow hP second ha.le) (rpow_le_rpow hP first hb.le) (rpow_nonneg hP _) (by positivity)
    _ = _ := by rw [mul_rpow hΛ.le (by positivity), mul_rpow hy.le hy.le, two_mul, rpow_add hy, rpow_add hy]; ring

private theorem sum_geometric_le (hκ : 0 < κ) (hκ' : κ ≤ 1) (m : ℕ) :
    ∑ i ∈ range m, (2 / 2 ^ i : ℝ) ^ (κ / 20) ≤ 80 / κ := by
  have lower : 1 + κ / 40 ≤ (2 : ℝ) ^ (κ / 20) := by
    rw [rpow_def_of_pos two_pos]
    linarith [add_one_le_exp (log 2 * (κ / 20)), mul_lt_mul_of_pos_right half_lt_log_two hκ]
  have upper : (2 : ℝ) ^ (κ / 20) * 2 ^ (κ / 20) ≤ 2 := by
    rw [← rpow_add two_pos]
    exact (rpow_le_rpow_of_exponent_le one_le_two (by linarith)).trans_eq (rpow_one 2)
  have term (i : ℕ) : (2 / 2 ^ i : ℝ) ^ (κ / 20) = 2 ^ (κ / 20) * ((2 : ℝ) ^ (κ / 20))⁻¹ ^ i := by
    rw [div_rpow zero_le_two (by positivity), inv_pow, ← rpow_natCast, ← rpow_natCast, ← rpow_mul zero_le_two,
      ← rpow_mul zero_le_two, mul_comm (i : ℝ), div_eq_mul_inv]
  simp only [term, ← mul_sum]
  generalize (2 : ℝ) ^ (κ / 20) = x at lower upper
  have hx : 1 < x := by linarith
  have x0 : 0 < x := by linarith
  calc _ ≤ x * (1 - x⁻¹)⁻¹ :=
        mul_le_mul_of_nonneg_left (sum_pow_le_inv_one_sub (by positivity) (inv_lt_one_of_one_lt₀ hx) _) x0.le
    _ = x * x / (x - 1) := by have := (sub_pos.2 hx).ne'; field_simp
    _ ≤ 2 / (κ / 40) := div_le_div₀ zero_le_two upper (by positivity) (by linarith)
    _ = _ := by field_simp; ring

/-- With an exponent slightly above `1/2`, the sum over the levels converges. -/
theorem IsDensity.sum_levels_le (hf : IsDensity μ f) (hκ : 0 < κ) (hκ' : κ ≤ 1) (m : ℕ) :
    ∑ i ∈ range m, 2 ^ i * (μ.pr fun σ => 2 ^ i ≤ f σ + 1) ^ (1 / 2 + κ / 4) ≤
      160 / κ * concentration μ f ^ (1 / 2 - κ / 5) := by
  have hΛ := hf.concentration_pos
  calc _ ≤ ∑ i ∈ range m, 2 * concentration μ f ^ (1 / 2 - κ / 5) * (2 / 2 ^ i : ℝ) ^ (κ / 20) := by
        refine sum_le_sum fun i _ => ?_
        have hs : (0 : ℝ) < 2 ^ i := by positivity
        have := hf.pr_level_rpow_le (a := 1 / 2 - κ / 5) (b := 9 * κ / 20) hs (by linarith) (by linarith)
        rw [show 1 / 2 - κ / 5 + 9 * κ / 20 = 1 / 2 + κ / 4 by ring,
          show 2 * (1 / 2 - κ / 5) + 9 * κ / 20 = 1 + κ / 20 by ring, rpow_add (div_pos two_pos hs), rpow_one] at this
        refine (mul_le_mul_of_nonneg_left this hs.le).trans_eq ?_
        rw [mul_left_comm, ← mul_assoc (2 ^ i), mul_div_cancel₀ _ hs.ne']
        ring
    _ ≤ 2 * concentration μ f ^ (1 / 2 - κ / 5) * (80 / κ) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_geometric_le hκ hκ' m) (by positivity)
    _ = _ := by ring

/-! ## From sets to densities -/

variable [Fintype E] {P P' Q : Setoid E} {σ : E}

namespace Expands

theorem pr_and_le_rpow (h : Expands κ P P' Q) (hκ : 0 < κ) (hκ' : κ ≤ 1 / 320) (σ : E) {X X' : E → Prop}
    (hX : ConstOnBlocks P X) (hX' : ConstOnBlocks P' X') :
    ((blockLaw Q σ).pr fun τ => X τ ∧ X' τ) ≤
      4 * (blockLaw Q σ).pr X ^ (1 / 2 + κ / 4) * (blockLaw Q σ).pr X' ^ (1 / 2 + κ / 4) := by
  have nonneg := (blockLaw Q σ).pr_nonneg
  have const : exp 2 ^ (1 / 2 + κ / 4) ≤ 4 := by
    rw [← exp_mul]
    exact (exp_le_exp.2 (by linarith)).trans (show exp (5 / 4) ≤ 4 by numerical)
  calc _ ≤ (((blockLaw Q σ).pr fun τ => X τ ∧ X' τ) ^ (2 - κ)) ^ (1 / 2 + κ / 4) := by
        rw [← rpow_mul (nonneg _)]
        exact (rpow_one _).ge.trans (rpow_le_rpow_of_exponent_ge' (nonneg _) (Law.pr_le_one _ _)
          (mul_nonneg (by linarith) (by linarith)) (by linarith [sq_nonneg κ]))
    _ ≤ _ := rpow_le_rpow (rpow_nonneg (nonneg _) _) (h.pr_and_le σ X X' hX hX') (by linarith)
    _ ≤ _ := by
        rw [mul_rpow (mul_nonneg (exp_pos 2).le (nonneg _)) (nonneg _), mul_rpow (exp_pos 2).le (nonneg _)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right const (rpow_nonneg (nonneg _) _))
          (rpow_nonneg (nonneg _) _)

/-- Across an expanding block, the exponent `1/2` of the Cauchy–Schwarz inequality can be lowered. -/
theorem ex_mul_le (h : Expands κ P P' Q) (hκ : 0 < κ) (hκ' : κ ≤ 1 / 320)
    (hf : IsDensity (blockLaw Q σ) f) (hg : IsDensity (blockLaw Q σ) g)
    (cf : ConstOnBlocks P f) (cg : ConstOnBlocks P' g) :
    ((blockLaw Q σ).ex fun τ => f τ * g τ) ≤ κ⁻¹ ^ 4 *
      (concentration (blockLaw Q σ) f ^ (1 / 2 - κ / 5) * concentration (blockLaw Q σ) g ^ (1 / 2 - κ / 5)) := by
  obtain ⟨m, levels⟩ := exists_ex_mul_le_sum_levels (blockLaw Q σ) hf.nonneg hg.nonneg
  let weight (f : E → ℝ) := ∑ i ∈ range m, 2 ^ i * ((blockLaw Q σ).pr fun τ => 2 ^ i ≤ f τ + 1) ^ (1 / 2 + κ / 4)
  have nonneg (f) : 0 ≤ weight f := sum_nonneg fun i _ => mul_nonneg (by positivity) (rpow_nonneg (Law.pr_nonneg _ _) _)
  have lf : weight f ≤ _ := hf.sum_levels_le hκ (by linarith) m
  have lg : weight g ≤ _ := hg.sum_levels_le hκ (by linarith) m
  calc _ ≤ 4 * (weight f * weight g) := by
        rw [sum_mul_sum, mul_sum]
        refine levels.trans (sum_le_sum fun i _ => (sum_le_sum fun j _ => ?_).trans (mul_sum _ _ _).ge)
        exact (mul_le_mul_of_nonneg_left (h.pr_and_le_rpow hκ hκ' σ (cf.comp (2 ^ i ≤ · + 1)) (cg.comp (2 ^ j ≤ · + 1)))
          (by positivity)).trans_eq (by ring)
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul lf lg (nonneg g) ((nonneg f).trans lf)) (by norm_num)
    _ ≤ _ := by
        have large : 320 ^ 2 ≤ κ⁻¹ ^ 2 := pow_le_pow_left₀ (by norm_num) ((le_inv_comm₀ (by norm_num) hκ).2 (by linarith)) 2
        rw [mul_mul_mul_comm, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_
          (mul_nonneg (rpow_nonneg hf.concentration_pos.le _) (rpow_nonneg hg.concentration_pos.le _))
        rw [div_eq_mul_inv]
        linarith [mul_le_mul_of_nonneg_right large (sq_nonneg κ⁻¹)]

end Expands

theorem IsDensity.avg (hf : IsDensity (blockLaw Q σ) f) (h : P ≤ Q) : IsDensity (blockLaw Q σ) (avg P f) :=
  ⟨avg_nonneg hf.nonneg P, (ex_blockLaw_avg h σ f).trans hf.ex_eq⟩

/-- **Lemma 6.2,** in logarithms. A step of the walk raises the concentration to the power `1 - κ/2`, up to a factor
`κ⁻⁵`. -/
theorem Expands.logb_concentration_avg_le (h : Expands κ P P' Q) (hκ : 0 < κ) (hκ' : κ ≤ 1 / 320)
    (hf : IsDensity (blockLaw Q σ) f) (cf : ConstOnBlocks P f) :
    logb 2 (concentration (blockLaw Q σ) (avg P' f)) ≤
      5 * logb 2 κ⁻¹ + (1 - κ / 2) * logb 2 (concentration (blockLaw Q σ) f) := by
  have hg := hf.avg h.le_right
  have Λ := hf.concentration_pos
  have Λ' := hg.concentration_pos
  have inner : ((blockLaw Q σ).ex fun τ => f τ * avg P' f τ) = concentration (blockLaw Q σ) (avg P' f) := by
    simp only [mul_comm (f _), concentration, sq]
    rw [(constOnBlocks_avg P' f).ex_mul_avg h.le_right]
  -- The Cauchy–Schwarz inequality gives a weak bound, and expansion a strong one.
  have weak : concentration (blockLaw Q σ) (avg P' f) ≤ concentration (blockLaw Q σ) f := by
    have := (blockLaw Q σ).ex_mul_sq_le f (avg P' f)
    rw [inner, sq] at this
    exact le_of_mul_le_mul_right this Λ'
  have strong := logb_two_le_logb_two Λ' (inner ▸ h.ex_mul_le hκ hκ' hf hg cf (constOnBlocks_avg P' f))
  rw [logb_mul (by positivity) (by positivity), logb_mul (by positivity) (by positivity), logb_pow,
    logb_rpow_eq_mul_logb_of_pos Λ, logb_rpow_eq_mul_logb_of_pos Λ'] at strong
  push_cast at strong
  -- Take `5/4` of the strong bound, and use the weak one to remove the new concentration from the right side.
  linarith [mul_le_mul_of_nonneg_left (logb_two_le_logb_two Λ' weak) (show 0 ≤ 3 / 8 - κ / 4 by linarith)]

end RealLDC
