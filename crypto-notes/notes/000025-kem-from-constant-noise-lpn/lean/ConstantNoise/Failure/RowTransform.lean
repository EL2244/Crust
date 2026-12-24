import ConstantNoise.Definitions.Strings
import Shared.LinearAlgebra.Estimates
import Shared.Probability.Basic
import Shared.Probability.Fourier.ComplexMean
import Shared.Probability.Fourier.Cube

/-!
# The transform of one row of the error pattern

A row is a random word z of 64 bits plus fresh noise. The bits of z need not be independent. Near the real axis we
expand the transform in the biases of the sums of bits, as the paper does. Further out, the fresh noise alone makes it
small enough.
-/

noncomputable section
namespace ConstantNoise.Failure
open Finset Real
variable {α θ : ℝ}

/-- The transform of one sign with mean `b`. -/
def bitTransform (b : ℝ) (ζ : ℂ) : ℂ := Complex.cosh ζ - b * Complex.sinh ζ

theorem sq_norm_cosh_sinh (a b α θ : ℝ) : ‖a * Complex.cosh ⟨α, θ⟩ - b * Complex.sinh ⟨α, θ⟩‖ ^ 2 =
    (a * cosh α - b * sinh α) ^ 2 + (b ^ 2 - a ^ 2) * sin θ ^ 2 := by
  have parts : a * Complex.cosh ⟨α, θ⟩ - b * Complex.sinh ⟨α, θ⟩ =
      ((a * cosh α - b * sinh α) * cos θ : ℝ) + ((a * sinh α - b * cosh α) * sin θ : ℝ) * Complex.I := by
    rw [Complex.mk_eq_add_mul_I, Complex.cosh_add, Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
    push_cast
    ring
  rw [parts, Complex.sq_norm, Complex.normSq_add_mul_I]
  linear_combination (a * cosh α - b * sinh α) ^ 2 * sin_sq_add_cos_sq θ + (b ^ 2 - a ^ 2) * sin θ ^ 2 * cosh_sq α

theorem sq_norm_bitTransform (b α θ : ℝ) :
    ‖bitTransform b ⟨α, θ⟩‖ ^ 2 = (cosh α - b * sinh α) ^ 2 + (b ^ 2 - 1) * sin θ ^ 2 := by
  simpa [bitTransform] using sq_norm_cosh_sinh 1 b α θ

theorem sq_norm_cosh (α θ : ℝ) : ‖Complex.cosh ⟨α, θ⟩‖ ^ 2 = cosh α ^ 2 - sin θ ^ 2 := by
  simpa [sub_eq_add_neg] using sq_norm_cosh_sinh 1 0 α θ

theorem sq_norm_sinh (α θ : ℝ) : ‖Complex.sinh ⟨α, θ⟩‖ ^ 2 = sinh α ^ 2 + sin θ ^ 2 := by
  simpa using sq_norm_cosh_sinh 0 1 α θ

theorem le_mul_exp_of_sq_le {x y v : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2 * (1 - 2 * v)) : x ≤ y * exp (-v) := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (h.trans ?_)
  rw [mul_pow, sq (exp _), ← exp_add]
  exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (-v + -v)]) (sq_nonneg _)

theorem norm_cosh_le (hα : α ^ 2 ≤ 0.0009) (θ : ℝ) : ‖Complex.cosh ⟨α, θ⟩‖ ≤ exp (α ^ 2 / 2 - 0.4995 * sin θ ^ 2) := by
  have gauss := cosh_le_exp_half_sq α
  have small : cosh α ≤ 1.00046 :=
    gauss.trans ((exp_le_one_add_add_sq (by linarith)).trans (by nlinarith [sq_nonneg α]))
  have square := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (cosh_pos α).le small 2) (sq_nonneg (sin θ))
  rw [sub_eq_add_neg, exp_add]
  refine (le_mul_exp_of_sq_le (cosh_pos α).le ?_).trans (mul_le_mul_of_nonneg_right gauss (exp_pos _).le)
  rw [sq_norm_cosh]
  linarith [sq_nonneg (sin θ)]

theorem cosh_sinh_small (hα : |α| ≤ 0.02) :
    α ^ 2 ≤ 0.0004 ∧ cosh α ≤ 1 + 0.5001 * α ^ 2 ∧ α - 0.0034 * α ^ 2 ≤ sinh α ∧ sinh α ≤ α + 0.0034 * α ^ 2 := by
  obtain ⟨lo, hi⟩ := abs_le.1 hα
  have square : α ^ 2 ≤ 0.0004 := by nlinarith
  have series (x : ℝ) (hx : |x| = |α|) : |exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6)| ≤ 0.00003 * α ^ 2 := by
    have h := exp_bound (x := x) (by linarith) (n := 4) (by norm_num)
    have fourth : |α| ^ 4 = α ^ 2 * α ^ 2 := by rw [← sq_abs α]; ring
    rw [hx, fourth] at h
    norm_num [sum_range_succ, Nat.factorial] at h
    linarith [mul_le_mul_of_nonneg_right square (sq_nonneg α), sq_nonneg α]
  obtain ⟨a, b⟩ := abs_le.1 (series α rfl)
  obtain ⟨c, d⟩ := abs_le.1 (series (-α) (abs_neg α))
  have lo' := mul_le_mul_of_nonneg_right lo (sq_nonneg α)
  have hi' := mul_le_mul_of_nonneg_right hi (sq_nonneg α)
  have := sq_nonneg α
  rw [cosh_eq, sinh_eq]
  exact ⟨square, by linarith, by linarith, by linarith⟩

variable (ν : Law (Str 64))

/-- The transform of the sum of the signs in a row: a word drawn from `ν`, plus fresh noise. -/
def rowTransform (ζ : ℂ) : ℂ := ν.cex fun z => ∏ r, bitTransform (7 / 8 * bitSign (z r)) ζ

/-- The bias of the sum of the entries of a row in the columns `I`. -/
def rowBias (I : Finset (Fin 64)) : ℝ := (7 / 8) ^ #I * ν.ex (Cube.chi I)

/-- The paper's γ: the mean contribution of a row to the true score. -/
def signal : ℝ := ∑ r, rowBias ν {r}

/-- The biases of the sums of two or more entries, discounted by the largest value of |tanh ζ| that we use. -/
def correlation : ℝ := ∑ I : Finset (Fin 64), if 2 ≤ #I then |rowBias ν I| * 0.0322 ^ (#I - 2) else 0

theorem correlation_nonneg : 0 ≤ correlation ν := sum_nonneg fun I _ => by split_ifs <;> positivity

theorem norm_sum_biases_le {ι : Type} [Fintype ι] (b : Finset ι → ℝ) (empty : b ∅ = 1) {t : ℂ} {t₀ : ℝ} (ht : ‖t‖ ≤ t₀) :
    ‖∑ I, b I * t ^ #I‖ ≤ ‖1 + (∑ r, b {r} : ℝ) * t‖ + (∑ I, if 2 ≤ #I then |b I| * t₀ ^ (#I - 2) else 0) * ‖t‖ ^ 2 := by
  classical
  have low : univ.filter (fun I : Finset ι => ¬ 2 ≤ #I) = insert ∅ (univ.powersetCard 1) := by
    ext I
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_powersetCard_univ, ← card_eq_zero]
    omega
  rw [← sum_filter_add_sum_filter_not univ (fun I => 2 ≤ #I), add_comm, low, sum_insert (by simp), powersetCard_one]
  refine (norm_add_le _ _).trans (add_le_add (by simp [empty, sum_mul]) ((norm_sum_le _ _).trans ?_))
  rw [← sum_filter, sum_mul]
  refine sum_le_sum fun I hI => ?_
  rw [norm_mul, norm_pow, Complex.norm_real, norm_eq_abs, ← pow_sub_mul_pow ‖t‖ (mem_filter.1 hI).2, ← mul_assoc]
  gcongr

/-- The paper's bound on the transform. -/
theorem norm_rowTransform_le {ζ : ℂ} (hc : Complex.cosh ζ ≠ 0) (ht : ‖Complex.sinh ζ‖ ≤ 0.0322 * ‖Complex.cosh ζ‖) :
    ‖rowTransform ν ζ‖ ≤
      ‖Complex.cosh ζ‖ ^ 63 * (‖bitTransform (signal ν) ζ‖ + correlation ν * (‖Complex.sinh ζ‖ ^ 2 / ‖Complex.cosh ζ‖)) := by
  obtain ⟨t, tanh⟩ : ∃ t, Complex.sinh ζ = -t * Complex.cosh ζ := ⟨-(Complex.sinh ζ / Complex.cosh ζ), by field_simp⟩
  have positive := norm_pos_iff.2 hc
  have factor (b : ℝ) : bitTransform b ζ = Complex.cosh ζ * (1 + b * t) := by rw [bitTransform, tanh]; ring
  have expansion : rowTransform ν ζ = Complex.cosh ζ ^ 64 * ∑ I, rowBias ν I * t ^ #I := by
    simp only [rowTransform, factor, prod_mul_distrib, prod_one_add, prod_const, card_univ, Fintype.card_fin,
      powerset_univ, Law.cex_const_mul, Law.cex_sum, Law.cex_mul_const, ← Complex.ofReal_prod, Law.cex_ofReal,
      Law.ex_const_mul, rowBias]
    rfl
  rw [tanh, norm_mul, norm_neg] at ht
  have bound : _ ≤ ‖1 + signal ν * t‖ + correlation ν * ‖t‖ ^ 2 := norm_sum_biases_le (rowBias ν)
    (by rw [rowBias, ν.ex_congr Cube.chi_empty]; simp) (le_of_mul_le_mul_right ht positive)
  rw [expansion, norm_mul, norm_pow]
  refine (mul_le_mul_of_nonneg_left bound (by positivity)).trans_eq ?_
  rw [factor, tanh, norm_mul, norm_mul, norm_neg]
  field_simp

/-- The bounds on the biases under which the transform falls off. -/
structure Mild : Prop where
  signal_nonneg : 0 ≤ signal ν
  signal_le : signal ν ≤ 1.88
  correlation_le : correlation ν ≤ 1.62

variable {ν}

/-- Near the real axis the transform falls off almost as fast as that of 64 independent bits. -/
theorem Mild.near (h : Mild ν) (hα : |α| ≤ 0.02) (hθ : sin θ ^ 2 ≤ 0.00063) :
    ‖rowTransform ν ⟨α, θ⟩‖ ≤ (1 - signal ν * α) * exp ((32.03 + 1.042 * correlation ν) * α ^ 2 - 28.4 * sin θ ^ 2) := by
  obtain ⟨square, cosh_le, le_sinh, sinh_le⟩ := cosh_sinh_small hα
  obtain ⟨γ0, γ1, R1⟩ := h
  have R0 := correlation_nonneg ν
  have hi := (abs_le.1 hα).2
  have α0 := sq_nonneg α
  have v0 := sq_nonneg (sin θ)
  have sinh_sq_le : sinh α ^ 2 ≤ 1.0004 * α ^ 2 := by
    linarith only [sinh_sq α, pow_le_pow_left₀ (cosh_pos α).le cosh_le 2, mul_le_mul_of_nonneg_right square α0, α0]
  have c : 0.9996 ≤ ‖Complex.cosh ⟨α, θ⟩‖ := le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) (by
    rw [sq_norm_cosh, cosh_sq]; linarith only [hθ, sq_nonneg (sinh α)])
  have s : ‖Complex.sinh ⟨α, θ⟩‖ ≤ 0.0321 := le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) (by
    rw [sq_norm_sinh]; linarith only [hθ, sinh_sq_le, square])
  have second : ‖Complex.sinh ⟨α, θ⟩‖ ^ 2 / ‖Complex.cosh ⟨α, θ⟩‖ ≤ 1.001 * (α ^ 2 + sin θ ^ 2) := by
    rw [div_le_iff₀ (by linarith only [c]), sq_norm_sinh]
    linarith only [mul_le_mul_of_nonneg_left c (add_nonneg α0 v0), sinh_sq_le, α0, v0]
  have real : 0.962 ≤ cosh α - signal ν * sinh α := by
    have : sinh α ≤ 0.0201 := by linarith only [sinh_le, hi, square]
    linarith only [one_le_cosh α, mul_le_mul_of_nonneg_left this γ0, γ1]
  have first : ‖bitTransform (signal ν) ⟨α, θ⟩‖ ≤ cosh α - signal ν * sinh α + 1.32 * sin θ ^ 2 := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by linarith only [real, v0]) ?_
    rw [sq_norm_bitTransform]
    linarith only [mul_le_mul_of_nonneg_right real v0, mul_le_mul_of_nonneg_right (pow_le_pow_left₀ γ0 γ1 2) v0,
      sq_nonneg (sin θ ^ 2), v0]
  have lead : 0.9624 ≤ 1 - signal ν * α := by linarith only [mul_le_mul_of_nonneg_left hi γ0, γ1]
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (0.507 + 1.001 * correlation ν) * α ^ 2 + 2.95 * sin θ ^ 2 := ⟨_, rfl⟩
  have δ0 : 0 ≤ δ := by rw [hδ]; positivity
  have bracket : ‖bitTransform (signal ν) ⟨α, θ⟩‖ + correlation ν * (‖Complex.sinh ⟨α, θ⟩‖ ^ 2 / ‖Complex.cosh ⟨α, θ⟩‖) ≤
      (1 - signal ν * α) * exp (1.04 * δ) :=
    calc _ ≤ 1 - signal ν * α + δ := by
          linarith only [first, hδ, cosh_le, mul_le_mul_of_nonneg_left second R0, mul_le_mul_of_nonneg_left le_sinh γ0,
            mul_le_mul_of_nonneg_right γ1 α0, mul_le_mul_of_nonneg_right R1 v0, α0, v0]
      _ ≤ (1 - signal ν * α) * (1.04 * δ + 1) := by linarith only [mul_le_mul_of_nonneg_right lead δ0, δ0]
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_one_le_exp _) (by linarith only [lead])
  refine (norm_rowTransform_le ν (norm_pos_iff.1 (by linarith only [c])) (by linarith only [c, s])).trans
    ((mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_cosh_le (by linarith only [square]) θ) 63) bracket
      (by positivity) (by positivity)).trans ?_)
  rw [mul_left_comm, ← exp_nat_mul, ← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by linarith only [lead])
  push_cast
  linarith only [hδ, α0, v0, mul_nonneg R0 α0]

/-- The fresh noise makes the transform fall off at every angle, though more slowly. -/
theorem norm_rowTransform_far (hα : |α| ≤ 0.02) :
    ‖rowTransform ν ⟨α, θ⟩‖ ≤ ‖rowTransform ν ⟨α, 0⟩‖ * exp (-(0.113 * sin θ ^ 2)) ^ 64 := by
  obtain ⟨square, cosh_le, le_sinh, sinh_le⟩ := cosh_sinh_small hα
  obtain ⟨lo, hi⟩ := abs_le.1 hα
  have one (b : F2) : ‖bitTransform (7 / 8 * bitSign b) ⟨α, θ⟩‖ ≤
      (cosh α - 7 / 8 * bitSign b * sinh α) * exp (-(0.113 * sin θ ^ 2)) := by
    have range : 0 ≤ cosh α - 7 / 8 * bitSign b * sinh α ∧ cosh α - 7 / 8 * bitSign b * sinh α ≤ 1.0178 := by
      rcases bitSign_eq_or b with e | e <;> rw [e] <;> constructor <;> linarith [one_le_cosh α]
    refine le_mul_exp_of_sq_le range.1 ?_
    rw [sq_norm_bitTransform, mul_pow, bitSign_sq]
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ range.1 range.2 2) (sq_nonneg (sin θ)), sq_nonneg (sin θ)]
  have real (b : ℝ) : bitTransform b ⟨α, 0⟩ = (cosh α - b * sinh α : ℝ) := by push_cast; rfl
  have onAxis : (ν.ex fun z => ∏ r, (cosh α - 7 / 8 * bitSign (z r) * sinh α)) ≤ ‖rowTransform ν ⟨α, 0⟩‖ := by
    simp only [rowTransform, real, ← Complex.ofReal_prod, Law.cex_ofReal, Complex.norm_real, norm_eq_abs, le_abs_self]
  refine (ν.norm_cex_le _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right onAxis (by positivity)))
  rw [← Law.ex_mul_const]
  refine ν.ex_mono fun z => ?_
  rw [norm_prod]
  refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) fun r _ => one (z r)).trans_eq ?_
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]

/-- The bound for all angles. -/
theorem Mild.decay (h : Mild ν) (hα : |α| ≤ 0.02) {v : ℝ} (small : v ≤ 0.000158) (hv : v ≤ sin θ ^ 2) :
    ‖rowTransform ν ⟨α, θ⟩‖ ≤ (1 - signal ν * α) * exp ((32.03 + 1.042 * correlation ν) * α ^ 2 - 28.4 * v) := by
  have lead : 0 ≤ 1 - signal ν * α := by
    linarith [mul_le_mul_of_nonneg_left (abs_le.1 hα).2 h.signal_nonneg, h.signal_le]
  rcases le_total (sin θ ^ 2) 0.00063 with near | far
  · exact (h.near hα near).trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) lead)
  · refine (norm_rowTransform_far hα).trans
      ((mul_le_mul_of_nonneg_right (h.near (θ := 0) hα (by norm_num)) (by positivity)).trans ?_)
    rw [mul_assoc, ← exp_nat_mul, ← exp_add, sin_zero]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by push_cast; linarith)) lead

end ConstantNoise.Failure
