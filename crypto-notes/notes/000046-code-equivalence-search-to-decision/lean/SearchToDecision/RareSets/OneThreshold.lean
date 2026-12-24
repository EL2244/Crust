import SearchToDecision.Rounds.Cases
import Shared.LinearAlgebra.GrowthTactic

/-!
# A noise-stable invariant has a stable threshold

A function `y` of norm `ν` is, up to a small error, a sum of approximate thresholds. The one at height `t` has measure at most
about `(ν / (ν + t))²`. If each of them lost most of its norm in a few steps, then so would `y`, because these norms add up to
only `ν` times a logarithm. So some threshold is the indicator of a stable set. This is the first part of the proof of Lemma
11.6.
-/

noncomputable section
namespace SearchToDecision
open Complexity Filter
open Fintype (card)
namespace RareSets

/-- The triangle inequality for standard deviations. -/
theorem variance_sum_le_sq {Ω J : Type} (μ : Law Ω) (S : Finset J) {f : J → Ω → ℝ} {w : J → ℝ} (nonneg : ∀ j, 0 ≤ w j)
    (le : ∀ j ∈ S, μ.variance (f j) ≤ w j ^ 2) : (μ.variance fun x => ∑ j ∈ S, f j x) ≤ (∑ j ∈ S, w j) ^ 2 := by
  rw [Law.variance_sum, sq, Finset.sum_mul_sum]
  gcongr with i hi j hj
  refine le_of_sq_le_sq ?_ (mul_nonneg (nonneg i) (nonneg j))
  grw [Law.covariance_sq_le, le i hi, le j hj, mul_pow]

theorem variance_add_le_sq {Ω : Type} {μ : Law Ω} {f g : Ω → ℝ} {a b : ℝ} (hf : μ.variance f ≤ a ^ 2) (hg : μ.variance g ≤ b ^ 2)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : (μ.variance fun x => f x + g x) ≤ (a + b) ^ 2 := by
  simpa using variance_sum_le_sq μ .univ (f := ![f, g]) (w := ![a, b]) (by simp [ha, hb]) (by simp [hf, hg])

/-- The sum of `n` approximate thresholds at distance `δ`. -/
def staircase (n : ℕ) (δ x : ℝ) : ℝ := ∑ j ∈ Finset.range n, δ * threshold (j * δ) δ x

variable {n : ℕ} {δ ν ζ : ℝ}

theorem abs_staircase_sub_le (δ_pos : 0 < δ) (total : n * δ = 1) {x : ℝ} (hx : |x| ≤ 1) :
    |staircase n δ x - max x 0| ≤ 2 * δ := by
  -- Each threshold lies between two ramps, and the sums of the ramps telescope.
  let hinge (x : ℝ) (j : ℕ) : ℝ := max (x - j * δ) 0
  have upper (j : ℕ) : δ * threshold (j * δ) δ x ≤ hinge (x + δ) j - hinge (x + δ) (j + 1) + δ * δ := by
    simp only [hinge, Nat.cast_succ]
    rcases le_total x (j * δ) with low | high
    · grw [threshold_le δ_pos hx low]
      grind
    · grw [threshold_le_one, ← mul_self_nonneg δ]
      grind
  have lower (j : ℕ) : hinge (x - δ) j - hinge (x - δ) (j + 1) ≤ δ * threshold (j * δ) δ x + δ * δ := by
    simp only [hinge, Nat.cast_succ]
    rcases le_total (j * δ + δ) x with high | low
    · grw [← le_threshold δ_pos hx high]
      grind
    · grw [← threshold_nonneg, ← mul_self_nonneg δ]
      grind
  have above := Finset.sum_le_sum fun j (_ : j ∈ Finset.range n) => upper j
  have below := Finset.sum_le_sum fun j (_ : j ∈ Finset.range n) => lower j
  rw [Finset.sum_add_distrib, Finset.sum_range_sub', Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, total,
    ← staircase] at above below
  simp only [hinge, total, Nat.cast_zero, zero_mul, sub_zero] at above below
  grind

theorem sum_div_le_harmonic (δ_pos : 0 < δ) (δ_le : δ ≤ ν) : ∑ j ∈ Finset.range n, δ / (ν + j * δ) ≤ harmonic n := by
  push_cast [harmonic]
  gcongr with j
  calc δ / (ν + j * δ) ≤ δ / (δ + j * δ) := by gcongr
    _ = (j + 1 : ℝ)⁻¹ := by field

variable {F ρ ι : Type} [Field F] [Fintype F] [Fintype ρ] [Fintype ι] {y : Matrix ρ ι F → ℝ}

/-- Seven steps multiply the norm of every threshold of `y` by at most `ζ`, apart from its mean. -/
def ThresholdsDecay (δ ν ζ : ℝ) (y : Matrix ρ ι F → ℝ) : Prop :=
  ∀ t μ, ν ^ 2 ≤ μ → 𝔼 Y, threshold t δ (y Y) ≤ μ → Var (T 7 fun Y => threshold t δ (y Y)) ≤ ζ ^ 2 * μ

theorem ThresholdsDecay.staircase_le (decay : ThresholdsDecay δ ν ζ y) (bounded : ∀ Y, |y Y| ≤ 1) (norm : 𝔼 Y, y Y ^ 2 ≤ ν ^ 2)
    (hζ : 0 ≤ ζ) (δ_pos : 0 < δ) (total : n * δ = 1) (ν_pos : 0 < ν) (ν_le : ν ≤ 1) (δ_le : δ ≤ (ν / 2) ^ 2) :
    Var (T 7 fun Y => staircase n δ (y Y)) ≤ (3 * ζ * ν * (1 + Real.log n)) ^ 2 := by
  have each {t : ℝ} (t_nonneg : 0 ≤ t) (t_le : t ≤ 1) :
      Var (T 7 fun Y => threshold t δ (y Y)) ≤ ζ ^ 2 * (9 * (ν / (ν + t)) ^ 2) := by
    have weight_ge : (ν / 2) ^ 2 ≤ (ν / (ν + t)) ^ 2 := by gcongr; linarith
    have chebyshev (Y) : threshold t δ (y Y) ≤ δ + 2 / (ν + t) ^ 2 * (y Y ^ 2 + ν ^ 2) := by
      rcases le_total (y Y) t with low | high
      · exact (threshold_le δ_pos (bounded Y) low).trans (le_add_of_nonneg_right (by positivity))
      · refine (threshold_le_one ..).trans (le_trans ?_ (le_add_of_nonneg_left δ_pos.le))
        rw [div_mul_eq_mul_div, one_le_div (by positivity)]
        linarith only [pow_le_pow_left₀ t_nonneg high 2, sq_nonneg (ν - t)]
    have measure : 𝔼 Y, threshold t δ (y Y) ≤ δ + 4 * (ν / (ν + t)) ^ 2 :=
      calc _ ≤ δ + 2 / (ν + t) ^ 2 * ((𝔼 Y, y Y ^ 2) + ν ^ 2) := by
            simpa only [Law.ex_add, Law.ex_const_mul, Law.ex_const] using Law.ex_mono (unif _) chebyshev
        _ ≤ δ + 2 / (ν + t) ^ 2 * (ν ^ 2 + ν ^ 2) := by gcongr
        _ = _ := by field
    exact decay t _ (by linarith only [weight_ge, sq_nonneg ν]) (by linarith only [measure, weight_ge, δ_le, δ_pos])
  have linear : (T 7 fun Y => staircase n δ (y Y)) =
      fun Y => ∑ j ∈ Finset.range n, δ * T 7 (fun Y => threshold (j * δ) δ (y Y)) Y := by
    funext Y
    simp only [T, staircase, Law.ex_sum, Law.ex_const_mul]
  rw [linear]
  refine (variance_sum_le_sq _ _ (w := fun j : ℕ => 3 * ζ * ν * (δ / (ν + j * δ))) (fun j => by positivity) fun j hj => ?_).trans
    (pow_le_pow_left₀ (Finset.sum_nonneg fun j _ => by positivity) ?_ 2)
  · have le_one : j * δ ≤ 1 := by grw [Finset.mem_range.1 hj, total]
    grw [Law.variance_const_mul, each (by positivity) le_one]
    exact le_of_eq (by ring)
  · grw [← Finset.mul_sum, sum_div_le_harmonic δ_pos (by nlinarith only [δ_le, ν_le, ν_pos]), harmonic_le_one_add_log]

/-- If all thresholds of `y` and of `-y` decay, then `y` does. -/
theorem ThresholdsDecay.variance_le (decay : ThresholdsDecay δ ν ζ y) (decay' : ThresholdsDecay δ ν ζ fun Y => -y Y)
    (bounded : ∀ Y, |y Y| ≤ 1) (norm : 𝔼 Y, y Y ^ 2 ≤ ν ^ 2) (hζ : 0 ≤ ζ) (δ_pos : 0 < δ) (total : n * δ = 1) (ν_pos : 0 < ν)
    (ν_le : ν ≤ 1) (δ_le : δ ≤ (ν / 2) ^ 2) : Var (T 7 y) ≤ (6 * ζ * ν * (1 + Real.log n) + 4 * δ) ^ 2 := by
  have positive := decay.staircase_le bounded norm hζ δ_pos total ν_pos ν_le δ_le
  have negative := decay'.staircase_le (by simpa using bounded) (by simpa using norm) hζ δ_pos total ν_pos ν_le δ_le
  let error (Y : Matrix ρ ι F) : ℝ := y Y - (staircase n δ (y Y) - staircase n δ (-y Y))
  have error_le (Y) : |error Y| ≤ 4 * δ := by
    have plus := abs_staircase_sub_le δ_pos total (bounded Y)
    have minus := abs_staircase_sub_le δ_pos total ((abs_neg _).trans_le (bounded Y))
    simp only [error, abs_le] at plus minus ⊢
    constructor <;> linarith only [plus, minus, max_zero_sub_eq_self (y Y)]
  have small : Var (T 7 error) ≤ (4 * δ) ^ 2 :=
    (Law.variance_le_ex_sq ..).trans (Law.ex_le_const _ fun Y => by grw [← sq_abs, abs_T_le 7 error_le Y])
  rw [← Law.variance_neg] at negative
  have both := variance_add_le_sq positive negative (by positivity) (by positivity)
  have all := variance_add_le_sq both small (by positivity) (by positivity)
  refine le_of_eq_of_le (congrArg _ (funext fun Y => ?_)) (all.trans_eq (by ring))
  simp only [error, T_sub_fun]
  ring

/-- With parameters that are powers of `r`, the logarithm costs only one factor `r`, whatever the exponent `a` is. -/
theorem ThresholdsDecay.variance_lt {r a : ℕ} (decay : ThresholdsDecay ((1 / r) ^ (a + 15)) ν ((1 / r) ^ 16) y)
    (decay' : ThresholdsDecay ((1 / r) ^ (a + 15)) ν ((1 / r) ^ 16) fun Y => -y Y) (bounded : ∀ Y, |y Y| ≤ 1)
    (norm : 𝔼 Y, y Y ^ 2 ≤ ν ^ 2) (r_large : (4000 : ℝ) ≤ r) (grows : 1 + (a + 15) * Real.log r ≤ r) (ν_pos : 0 < ν)
    (ν_le : ν ≤ 1) (ν_ge : 1 / r ^ a ≤ ν ^ 2) : (r ^ 4) ^ 7 * (Var (T 7 y) * 2 ^ 2) < ν ^ 2 := by
  have r_pos : (0 : ℝ) < r := by linarith only [r_large]
  have sq_le : ν ^ 2 ≤ ν := pow_le_of_le_one ν_pos.le ν_le two_ne_zero
  have log_le : 1 + Real.log (r ^ (a + 15) : ℕ) ≤ r := by simpa using grows
  have ε_pos : (0 : ℝ) < 1 / r := by positivity
  have ε_le : (1 / r : ℝ) ≤ 1 / 4000 := by gcongr
  have cancel := one_div_mul_cancel r_pos.ne'
  rw [← one_div_pow] at ν_ge
  generalize (1 / r : ℝ) = ε at *
  have total : ((r ^ (a + 15) : ℕ) : ℝ) * ε ^ (a + 15) = 1 := by rw [Nat.cast_pow, mul_comm, ← mul_pow, cancel, one_pow]
  have δ_le : ε ^ (a + 15) ≤ ν ^ 2 * ε ^ 15 := by grw [pow_add, ν_ge]
  have small : ε ^ 15 ≤ 1 / 4000 := (pow_le_of_le_one ε_pos.le (by linarith only [ε_le]) (by decide)).trans ε_le
  have fast := decay.variance_le decay' bounded norm (by positivity) (by positivity) total ν_pos ν_le
    (δ_le.trans (by nlinarith only [small, sq_nonneg ν]))
  calc ((r : ℝ) ^ 4) ^ 7 * (Var (T 7 y) * 2 ^ 2)
      ≤ (r ^ 4) ^ 7 * ((6 * ε ^ 16 * ν * r + 4 * (ν * ε ^ 15)) ^ 2 * 2 ^ 2) := by grw [fast, log_le, δ_le, sq_le]
    _ = ((12 * (ε * r) + 8) * ε) ^ 2 * (ε * r) ^ 28 * ν ^ 2 := by ring
    _ < ν ^ 2 := mul_lt_of_lt_one_left (by positivity) (by rw [cancel]; nlinarith only [ε_le, ε_pos])

variable (F) in
/-- A noise-stable invariant gives a nonnegative invariant of measure at most `μ` that keeps the variance `μ / r³²` after
seven steps. The exponent 32 does not depend on `D`. -/
theorem exists_stable_threshold [Bits F] (D : ℕ) : ∃ ω : ℕ, ∀ᶠ r : ℕ in atTop, ∀ (X : Setting F) (H : ℕ) (s : ℝ), 1 ≤ s →
    X.NoiseStable H s D (r ^ 2) → ∃ (σ : X.Mat → ℝ) (B : Finset X.Col) (μ : ℝ), X.Invariant σ B (r ^ ω * s) ∧ B.card ≤ H ∧
      (∀ Y, 0 ≤ σ Y) ∧ 𝔼 Y, σ Y ≤ μ ∧ (1 / r) ^ (4 * D) ≤ μ ∧ (1 / r) ^ 32 * μ ≤ Var (T 7 σ) := by
  have grows (a : ℝ) : ∀ᶠ r : ℕ in atTop, 1 + a * Real.log r ≤ r := by growth
  refine ⟨(4 * D + 15) * 3 + 1, ?_⟩
  filter_upwards [grows ((4 * D : ℕ) + 15), eventually_ge_atTop 4000] with r grows r_large X H s hs ⟨y, B, hy, few, stable⟩
  replace r_large : (4000 : ℝ) ≤ r := by exact_mod_cast r_large
  have r_ge : (1 : ℝ) ≤ r := by linarith only [r_large]
  rw [Nat.cast_pow, ← pow_mul, ← mul_assoc, show 2 * 2 = 4 from rfl] at stable
  -- Let `ν` be the standard deviation of `T D y`. By log-convexity, seven more steps lose little of it.
  have slow := variance_T_le_mul y (D := D) (r := r ^ 4) (by positivity) (variance_le_one _ hy.abs_le) (by rwa [← pow_mul]) 7
  obtain ⟨ν, ν_pos, ν_sq⟩ : ∃ ν, 0 < ν ∧ ν ^ 2 = Var (T D y) :=
    ⟨_, Real.sqrt_pos.2 (lt_trans (by positivity) stable), Real.sq_sqrt (Law.variance_nonneg ..)⟩
  have ν_le : ν ≤ 1 := by nlinarith only [ν_sq.trans_le (variance_le_one _ (hy.T D).abs_le), ν_pos]
  rw [← ν_sq] at stable slow
  have cost : 1000 / ((1 / r : ℝ) ^ (4 * D + 15)) ^ 3 * (s + 1 + 1 + 1) ≤ r ^ ((4 * D + 15) * 3 + 1) * s :=
    calc _ = r ^ ((4 * D + 15) * 3) * (1000 * (s + 3)) := by rw [one_div_pow]; field
      _ ≤ r ^ ((4 * D + 15) * 3) * (r * s) := by gcongr _ * ?_; nlinarith only [r_large, hs]
      _ = _ := by ring
  -- If no threshold were stable, they would lose much more.
  by_contra! none
  have decay {z : X.Mat → ℝ} (hz : X.Invariant z B (s + 1 + 1 + 1)) :
      ThresholdsDecay ((1 / r) ^ (4 * D + 15)) ν ((1 / r) ^ 16) z := by
    intro t μ μ_ge mean
    have hσ := hz.threshold (δ := (1 / r) ^ (4 * D + 15)) (by linarith only [hs]) t (by positivity)
      (pow_le_one₀ (by positivity) (div_le_self zero_le_one r_ge))
    rw [← pow_mul]
    exact (none _ B μ (hσ.mono cost) few (fun _ => threshold_nonneg ..) mean
      ((one_div_pow ..).trans_le (stable.le.trans μ_ge))).le
  have hz := (hy.T D).center
  have norm : 𝔼 Y, ((T D y Y - 𝔼 Z, T D y Z) / 2) ^ 2 ≤ ν ^ 2 := by
    simp only [div_pow, Law.ex_div_const]
    exact (div_le_self (Law.variance_nonneg ..) (by norm_num)).trans ν_sq.ge
  have centered : (T 7 fun Y => (T D y Y - 𝔼 Z, T D y Z) / 2) = fun Y => (T (7 + D) y Y + -(𝔼 Z, T D y Z)) / 2 := by
    funext Y
    rw [T_div_const, T_sub_fun, T_const, T_add 7 D, sub_eq_add_neg]
  have fast := (decay (hz.mono (by linarith only))).variance_lt
    (decay ((hz.const_mul (c := -1) (by simp)).congr fun _ => (neg_one_mul _).symm))
    hz.abs_le norm r_large grows ν_pos ν_le stable.le
  rw [centered, Law.variance_div_const, Law.variance_add_const, div_mul_cancel₀ _ (by norm_num)] at fast
  exact not_le.2 fast slow

end RareSets

end SearchToDecision
