import RingLPN.Ring.Basic
import Shared.LinearAlgebra.Estimates
import Shared.Probability.Coupling
import Shared.Probability.Fourier.Bias
import Shared.Probability.Gaussian.Poisson

/-!
# Errors as sums of random monomials (Section 4.1)

`monomials n t` is the paper's `M_t`, and `poisson n μ` is its `P_μ`. We define `P_μ` by its independent coefficients, and prove
that it is the sum of a Poisson number of monomials (`hasSum_poisson`). Laws are compared through their characters.
-/

noncomputable section
namespace RingLPN
open Complexity Finset Real

/-- The law of the sum of independent draws. -/
def conv {G : Type} [Add G] (ψ χ : Law G) : Law G := ψ.bind fun x => χ.map fun y => x + y

@[inherit_doc] scoped infixl:70 " ⋆ " => conv

section
variable {G : Type} [AddCommMonoid G]

theorem ex_conv (ψ χ : Law G) (g : G → ℝ) : (ψ ⋆ χ).ex g = ψ.ex fun x => χ.ex fun y => g (x + y) := rfl

theorem conv_comm (ψ χ : Law G) : ψ ⋆ χ = χ ⋆ ψ :=
  Law.ext' fun g => by rw [ex_conv, ex_conv, Law.ex_comm]; simp only [add_comm]

theorem conv_assoc (ψ χ ω : Law G) : ψ ⋆ χ ⋆ ω = ψ ⋆ (χ ⋆ ω) := Law.ext' fun g => by simp only [ex_conv, add_assoc]

@[simp] theorem conv_zero (ψ : Law G) : ψ ⋆ .pure 0 = ψ := Law.ext' fun g => by simp only [ex_conv, Law.ex_pure, add_zero]

theorem pi_conv {ι : Type} [Finite ι] (ψ χ : ι → Law G) : (Law.pi fun i => ψ i ⋆ χ i) = Law.pi ψ ⋆ Law.pi χ :=
  (Law.pi_bind _ _).trans (Law.bind_congr _ fun _ => Law.pi_map _ _)

end

variable (n : ℕ) [NeZero n]

/-- The sum of `t` independent uniform monomials. -/
def monomials (t : ℕ) : Law (R n) := law fun j : Fin t → ZMod n => ∑ i, mono (j i)

/-- The probability that a Poisson variable with mean `μ / n` is odd. -/
def rate (μ : ℝ) : ℝ := (1 - exp (-(2 * μ / n))) / 2

/-- The sum of a Poisson number of uniform monomials, with mean `μ ≥ 0`. -/
def poisson (μ : ℝ) : Law (R n) := (bernoulliBits (ZMod n) (rate n μ)).map R.ofTable

/-- `Λ(w)`, the mean number of monomials in an error of expected weight `w`. -/
def level (w : ℝ) : ℝ := -(n / 2) * log (1 - 2 * w / n)

variable {n} {μ ν w : ℝ}

theorem cast_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)

theorem rate_nonneg (h : 0 ≤ μ) : 0 ≤ rate n μ := by
  have : exp (-(2 * μ / n)) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  rw [rate]
  linarith
theorem rate_le_half : rate n μ ≤ 1 / 2 := by rw [rate]; linarith [exp_pos (-(2 * μ / n))]
theorem rate_le : rate n μ ≤ μ / n := by
  rw [rate]
  linarith [one_sub_le_exp_neg (2 * μ / n), mul_div_assoc 2 μ n]

theorem rate_le_one : rate n μ ≤ 1 := rate_le_half.trans (by norm_num)

/-! ## Characters -/

/-- The mean of the character `x ↦ (-1) ^ ⟨ξ, x⟩`. -/
def bias (ψ : Law (R n)) (ξ : ZMod n → F2) : ℝ := ψ.ex fun x => bitSign (ξ ⬝ᵥ x.coeff)

theorem ext_bias {ψ χ : Law (R n)} (h : ∀ ξ, bias ψ ξ = bias χ ξ) : ψ = χ := by
  rw [← R.map_ofTable ψ, Law.ext_bias (μ := ψ.map R.ofTable.symm) (ν := χ.map R.ofTable.symm) h, R.map_ofTable]

theorem bias_conv (ψ χ : Law (R n)) (ξ : ZMod n → F2) : bias (ψ ⋆ χ) ξ = bias ψ ξ * bias χ ξ :=
  Law.bias_add (ψ.map R.ofTable.symm) (χ.map R.ofTable.symm) ξ

theorem bias_monomials (t : ℕ) (ξ : ZMod n → F2) : bias (monomials n t) ξ = (1 - 2 * hammingNorm ξ / n : ℝ) ^ t := by
  have one : ((unif (ZMod n)).ex fun j => bitSign (ξ j)) = 1 - 2 * hammingNorm ξ / n := by
    rw [Law.ex_bitSign, Law.pr_congr _ (F := fun j => ξ j ≠ 0) fun _ => (not_iff_comm.1 F2.ne_one_iff).symm,
      pr_unif, ZMod.card, mul_div_assoc, hammingNorm]
  have dot (j : Fin t → ZMod n) : ξ ⬝ᵥ (∑ i, mono (j i)).coeff = ∑ i, ξ (j i) := by
    simp only [dotProduct, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, mul_sum]
    rw [sum_comm]
    simp [R.coeff_mono]
  simp only [bias, monomials, ex_law, dot, bitSign_sum]
  rw [ex_unif_prod fun (_ : Fin t) j => bitSign (ξ j), one, prod_const, card_univ, Fintype.card_fin]

theorem bias_poisson (h : 0 ≤ μ) (ξ : ZMod n → F2) : bias (poisson n μ) ξ = exp (-(2 * μ * hammingNorm ξ / n)) := by
  refine (bias_bernoulli (rate_nonneg (n := n) h) rate_le_one ξ).trans ?_
  rw [show 1 - 2 * rate n μ = exp (-(2 * μ / n)) by rw [rate]; ring, ← exp_nat_mul]
  exact congrArg exp (by ring)

/-! ## Sums -/

@[simp] theorem monomials_zero : monomials n 0 = .pure 0 := by simp [monomials]
theorem monomials_one : monomials n 1 = law mono := by
  simpa [monomials] using law_equiv (Equiv.funUnique (Fin 1) (ZMod n)) mono
theorem monomials_add (t u : ℕ) : monomials n (t + u) = monomials n t ⋆ monomials n u :=
  ext_bias fun ξ => by simp only [bias_conv, bias_monomials, pow_add]

theorem ex_monomials_succ (t : ℕ) (g : R n → ℝ) :
    (monomials n (t + 1)).ex g = (monomials n t).ex fun x => (unif (ZMod n)).ex fun j => g (x + mono j) := by
  rw [monomials_add, monomials_one]
  rfl

@[simp] theorem poisson_zero : poisson n 0 = .pure 0 :=
  (ext_bias fun ξ => by rw [bias_poisson le_rfl, bias_monomials]; simp).trans monomials_zero

theorem poisson_add (hμ : 0 ≤ μ) (hν : 0 ≤ ν) : poisson n (μ + ν) = poisson n μ ⋆ poisson n ν :=
  ext_bias fun ξ => by
    rw [bias_conv, bias_poisson hμ, bias_poisson hν, bias_poisson (add_nonneg hμ hν), ← exp_add]
    exact congrArg exp (by ring)

/-- `P_μ` is the mixture of the `M_t` with Poisson weights. -/
theorem hasSum_poisson (h : 0 ≤ μ) (g : R n → ℝ) :
    HasSum (fun t => poissonMass μ t * (monomials n t).ex g) ((poisson n μ).ex g) := by
  have expand (ψ : Law (R n)) : ψ.ex g = ∑ ξ, Cube.coeffAt (fun x => g (R.ofTable x)) ξ * bias ψ ξ :=
    (congrArg (·.ex g) (R.map_ofTable ψ)).symm.trans
      ((ψ.map R.ofTable.symm).ex_eq_sum_coeffAt_mul_bias fun x => g (R.ofTable x))
  simp only [expand, mul_sum, bias_monomials, bias_poisson h, mul_left_comm (poissonMass μ _)]
  exact hasSum_sum fun ξ _ => .mul_left _ ((hasSum_poissonMass_mul_pow μ _).congr_value (congrArg exp (by ring)))

/-! ## Expected weight -/

theorem one_sub_rate_pos (h : w < n / 2) : 0 < 1 - 2 * w / n := sub_pos.2 ((div_lt_one cast_pos).2 (by linarith))

/-- Equation (4.1). -/
theorem expectedWeight_eq_poisson (h : w < n / 2) : expectedWeight n w = poisson n (level n w) := by
  have pos := cast_pos (n := n)
  have : -(2 * level n w / n) = log (1 - 2 * w / n) := by rw [level]; field_simp
  rw [expectedWeight, poisson, rate, this, exp_log (one_sub_rate_pos h)]
  congr 2
  ring

theorem le_level (h : w < n / 2) : w ≤ level n w := by
  have pos := cast_pos (n := n)
  calc w = -(n / 2) * (1 - 2 * w / n - 1) := by field_simp; ring
    _ ≤ level n w := mul_le_mul_of_nonpos_left (log_le_sub_one_of_pos (one_sub_rate_pos h)) (by linarith)

theorem level_le (h0 : 0 ≤ w) (h : w ≤ n / 4) : level n w ≤ w + 4 * w ^ 2 / n := by
  have pos := cast_pos (n := n)
  have rest := one_sub_rate_pos (n := n) (w := w) (by linarith)
  have half : 2 * w / n ≤ 1 / 2 := by rw [div_le_iff₀ pos]; linarith
  have inv : (1 - 2 * w / n)⁻¹ ≤ 1 + 2 * w / n + 2 * (2 * w / n) ^ 2 := by
    rw [← one_div, div_le_iff₀ rest]
    nlinarith [mul_nonneg (sq_nonneg (2 * w / n)) (sub_nonneg.2 half)]
  calc level n w ≤ -(n / 2) * -(2 * w / n + 2 * (2 * w / n) ^ 2) :=
        mul_le_mul_of_nonpos_left (by linarith [one_sub_inv_le_log_of_pos rest]) (by linarith)
    _ = w + 4 * w ^ 2 / n := by field_simp; ring

/-- `K` errors of expected weight `v ≤ w / K` have no more monomials than one of expected weight `w`. -/
theorem mul_level_le {v : ℝ} {K : ℕ} (h0 : 0 ≤ v) (le : K * v ≤ w) (h : w < n / 2) : K * level n v ≤ level n w := by
  have pos := cast_pos (n := n)
  obtain rfl | hK := K.eq_zero_or_pos
  · simpa using le_trans (by simpa using le) (le_level h)
  have hv : v ≤ w := (le_mul_of_one_le_left h0 (by exact_mod_cast hK)).trans le
  have : 1 - 2 * w / n ≤ (1 - 2 * v / n) ^ K :=
    calc 1 - 2 * w / n ≤ 1 - 2 * (K * v) / n := by gcongr
      _ = 1 - K * (2 * v / n) := by ring
      _ ≤ _ := one_sub_mul_le_one_sub_pow (by rw [div_le_iff₀ pos]; linarith) K
  rw [level, mul_left_comm, ← log_pow]
  exact mul_le_mul_of_nonpos_left (log_le_log (one_sub_rate_pos h) this) (by linarith)

theorem ex_weight (h0 : 0 ≤ w) (h1 : w ≤ n) : ((expectedWeight n w).ex fun e => e.weight) = w := by
  have pos := cast_pos (n := n)
  simp only [expectedWeight, Law.ex_map, R.weight_eq_sum, R.coeff_ofTable, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero]
  rw [bernoulliBits, Law.ex_pi_sum _ _ fun _ (b : F2) => if b = 1 then 1 else 0,
    ex_bernoulliBit (by positivity) ((div_le_one pos).2 h1)]
  simp [mul_div_cancel₀ _ pos.ne']

theorem close_poisson (hμ : 0 ≤ μ) (hν : 0 ≤ ν) : Close |μ - ν| (poisson n μ) (poisson n ν) := by
  wlog le : ν ≤ μ generalizing μ ν
  · exact abs_sub_comm ν μ ▸ (this hν hμ (le_of_not_ge le)).symm
  have gap := sub_nonneg.2 le
  have bit : Close (rate n (μ - ν)) (coin (rate n (μ - ν))) (coin (rate n 0)) := statDist_le_iff.1 <| by
    rw [statDist_coin (rate_nonneg gap) rate_le_one (rate_nonneg le_rfl) rate_le_one,
      show rate n 0 = 0 by simp [rate], sub_zero, abs_of_nonneg (rate_nonneg gap)]
  have small : Close |μ - ν| (poisson n (μ - ν)) (poisson n 0) := (((bit.map _).iid (ZMod n)).map R.ofTable).mono <| by
    rw [ZMod.card, abs_of_nonneg gap, ← le_div_iff₀' cast_pos]
    exact rate_le
  have : Close |μ - ν| (poisson n ν ⋆ poisson n (μ - ν)) (poisson n ν ⋆ poisson n 0) := .bind _ fun _ => small.map _
  rwa [← poisson_add hν gap, add_sub_cancel, poisson_zero, conv_zero] at this

/-! ## Flipping a position -/

/-- The odds of an error are `tanh (μ / n) ≤ μ / n`. -/
theorem rate_le_odds (h : 0 ≤ μ) : rate n μ ≤ μ / n * (1 - rate n μ) := by
  have key (x : ℝ) (hx : 0 ≤ x) : 1 - x ≤ (1 + x) * exp (-(2 * x)) := by
    obtain large | small := le_or_gt 1 x
    · exact (sub_nonpos.2 large).trans (by positivity)
    rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
    have bound := exp_le_one_add_add_sq_div (x := 2 * x) (by linarith) (by linarith)
    have : (1 - x) * ((2 * x) ^ 2 / (2 * (1 - 2 * x / 3))) ≤ 2 * x ^ 2 := by
      rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
      nlinarith [pow_nonneg hx 3]
    nlinarith [mul_le_mul_of_nonneg_left bound (sub_nonneg.2 small.le)]
  rw [rate, mul_div_assoc]
  linarith [key (μ / n) (by positivity)]

/-- The coefficient at `j` can be drawn last. -/
theorem exists_split (h : 0 ≤ μ) (j : ZMod n) : ∃ χ : Law (R n), (∀ x ∈ χ.support, x.coeff j = 0) ∧
    ∀ g, (poisson n μ).ex g = χ.ex fun x => rate n μ * g (x + mono j) + (1 - rate n μ) * g x := by
  refine ⟨(bernoulliBits (ZMod n) (rate n μ)).map fun x => R.ofTable (Function.update x j 0), by simp, fun g => ?_⟩
  refine (Law.ex_pi_update _ j _).trans (Law.ex_congr _ fun x => ?_)
  have : R.ofTable (Function.update x j 0) + mono j = R.ofTable (Function.update x j 1) :=
    R.ext fun i => by by_cases eq : i = j <;> simp [R.coeff_mono, eq]
  simp only [ex_bernoulliBit (rate_nonneg h) rate_le_one, Law.ex_pure, this]

/-- Equation (4.3): an error at `j` is at most `μ / n` times as likely as none. -/
theorem ex_flip_error_le (h : 0 ≤ μ) {g : R n → ℝ} (hg : ∀ x, 0 ≤ g x) (j : ZMod n) :
    ((poisson n μ).ex fun e => if e.coeff j = 1 then g (e + mono j) else 0) ≤ μ / n * (poisson n μ).ex g := by
  obtain ⟨χ, clear, split⟩ := exists_split h j
  have p0 := rate_nonneg (n := n) h
  rw [split, split, ← Law.ex_const_mul]
  refine χ.ex_mono_support fun x hx => ?_
  calc _ = rate n μ * g x := by simp [clear x hx, R.coeff_mono]
    _ ≤ μ / n * (1 - rate n μ) * g x := mul_le_mul_of_nonneg_right (rate_le_odds h) (hg x)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (mul_nonneg p0 (hg _))) (by positivity)

/-- A flip makes no outcome more than `1 / rate` times as likely. -/
theorem rate_mul_ex_flip_le (h : 0 ≤ μ) {g : R n → ℝ} (hg : ∀ x, 0 ≤ g x) (j : ZMod n) :
    (rate n μ * (poisson n μ).ex fun e => g (e + mono j)) ≤ (poisson n μ).ex g := by
  obtain ⟨χ, -, split⟩ := exists_split h j
  have p0 := rate_nonneg (n := n) h
  have p1 := rate_le_half (n := n) (μ := μ)
  rw [split, split, ← Law.ex_const_mul]
  refine χ.ex_mono fun x => ?_
  rw [CharTwo.add_cancel_right]
  nlinarith [mul_nonneg (sq_nonneg (rate n μ)) (hg (x + mono j)),
    mul_nonneg (show 0 ≤ 1 - rate n μ - rate n μ ^ 2 by nlinarith) (hg x)]

end RingLPN
