import Shared.Probability.Fourier.Binary
import Shared.Probability.LeftoverHash
import Shared.Probability.Basic

/-! # Linear tests: the piling-up lemma and Vazirani's XOR lemma -/

noncomputable section

open Finset Cube

variable {α ι κ : Type*} {p q ε : ℝ}

/-! ## Sums of independent bits -/

/-- The piling-up lemma: the biases of independent bits multiply. -/
theorem piling_up [Finite κ] {A : κ → Type*} (μ : ∀ k, Law (A k)) (s : Finset κ) (b : ∀ k, A k → ZMod 2) :
    ((Law.pi μ).ex fun x => bitSign (∑ k ∈ s, b k (x k))) = ∏ k ∈ s, (μ k).ex fun a => bitSign (b k a) := by
  simp only [bitSign_sum]
  exact Law.ex_pi_prod_finset μ s fun k a => bitSign (b k a)
/-- The piling-up lemma, for the probability that the sum is 1. -/
theorem piling_up_pr [Finite κ] {A : κ → Type*} (μ : ∀ k, Law (A k)) (s : Finset κ) (b : ∀ k, A k → ZMod 2) :
    ((Law.pi μ).pr fun x => ∑ k ∈ s, b k (x k) = 1) = (1 - ∏ k ∈ s, (1 - 2 * (μ k).pr fun a => b k a = 1)) / 2 := by
  have h := piling_up μ s b
  simp only [Law.ex_bitSign] at h
  linarith
theorem ex_bernoulliBit_bitSign (h0 : 0 ≤ p) (h1 : p ≤ 1) : ((bernoulliBit p).ex fun b => bitSign b) = 1 - 2 * p := by
  rw [ex_bernoulliBit h0 h1, bitSign_one, bitSign_zero]
  ring
theorem bernoulliBit_add (p0 : 0 ≤ p) (p1 : p ≤ 1) (q0 : 0 ≤ q) (q1 : q ≤ 1) :
    bernoulliBit (p * (1 - q) + (1 - p) * q) = (bernoulliBit q).bind fun b => (bernoulliBit p).map fun a => a + b := by
  have p2 := sub_nonneg.2 p1
  have q2 := sub_nonneg.2 q1
  refine Law.ext' fun φ => ?_
  rw [ex_bernoulliBit (add_nonneg (mul_nonneg p0 q2) (mul_nonneg p2 q0)) (by linarith [mul_nonneg p0 q0, mul_nonneg p2 q2])]
  simp only [Law.ex_bind, Law.ex_map, ex_bernoulliBit p0 p1, ex_bernoulliBit q0 q1, zero_add, add_zero,
    (by decide : (1 + 1 : ZMod 2) = 0)]
  ring
/-- The sum of two independent Bernoulli vectors is a Bernoulli vector. -/
theorem bernoulli_add [Finite ι] (p0 : 0 ≤ p) (p1 : p ≤ 1) (q0 : 0 ≤ q) (q1 : q ≤ 1) :
    bernoulliBits ι (p * (1 - q) + (1 - p) * q) = (bernoulliBits ι q).bind fun e' => (bernoulliBits ι p).map fun e => e + e' := by
  simp only [bernoulliBits, Law.iid, bernoulliBit_add p0 p1 q0 q1, Law.pi_bind, Law.pi_map]
  rfl
/-- Noise can be raised to any higher rate up to one half, by adding independent noise. -/
theorem exists_bernoulli_add [Finite ι] {r : ℝ} (p0 : 0 ≤ p) (le : p ≤ r) (half : r ≤ 1 / 2) :
    ∃ q, 0 ≤ q ∧ q ≤ 1 / 2 ∧ bernoulliBits ι r = (bernoulliBits ι q).bind fun e' => (bernoulliBits ι p).map fun e => e + e' := by
  obtain ⟨q, q0, q1, e⟩ : ∃ q, 0 ≤ q ∧ q ≤ 1 / 2 ∧ p * (1 - q) + (1 - p) * q = r := by
    rcases le.eq_or_lt with rfl | lt
    · exact ⟨0, le_rfl, by norm_num, by ring⟩
    have pos : 0 < 1 - 2 * p := by linarith
    exact ⟨(r - p) / (1 - 2 * p), div_nonneg (sub_nonneg.2 le) pos.le, (div_le_iff₀ pos).2 (by linarith),
      by linear_combination div_mul_cancel₀ (r - p) pos.ne'⟩
  exact ⟨q, q0, q1, e ▸ bernoulli_add p0 (by linarith) q0 (by linarith)⟩

/-! ## The biases of a law -/

variable [Fintype ι]

namespace Law

@[simp] theorem bias_zero (μ : Law (ι → ZMod 2)) : μ.bias 0 = 1 := by simp [bias]
theorem abs_bias_le_one (μ : Law (ι → ZMod 2)) (y : ι → ZMod 2) : |μ.bias y| ≤ 1 :=
  μ.abs_ex_le_const fun _ => (abs_bitSign _).le
theorem bias_eq_pr (μ : Law (ι → ZMod 2)) (y : ι → ZMod 2) : μ.bias y = 1 - 2 * μ.pr fun x => y ⬝ᵥ x = 1 :=
  μ.ex_bitSign _
theorem bias_eq_ex_chi (μ : Law (ι → ZMod 2)) (y : ι → ZMod 2) : μ.bias y = μ.ex fun x => chi (ones y) x :=
  μ.ex_congr (bitSign_dotProduct y)
theorem bias_pure (x y : ι → ZMod 2) : (Law.pure x).bias y = bitSign (y ⬝ᵥ x) := rfl
theorem bias_bind (μ : Law α) (f : α → Law (ι → ZMod 2)) (y) : (μ.bind f).bias y = μ.ex fun a => (f a).bias y := rfl
theorem bias_map (μ : Law α) (f : α → ι → ZMod 2) (y) : (μ.map f).bias y = μ.ex fun a => bitSign (y ⬝ᵥ f a) := rfl
theorem bias_map_mulVec [Fintype κ] (μ : Law (ι → ZMod 2)) (A : Matrix κ ι (ZMod 2)) (y : κ → ZMod 2) :
    (μ.map A.mulVec).bias y = μ.bias (Matrix.vecMul y A) := by simp only [bias, ex_map, Matrix.dotProduct_mulVec]
/-- The biases of independent summands multiply. -/
theorem bias_add (μ ν : Law (ι → ZMod 2)) (y : ι → ZMod 2) :
    (μ.bind fun a => ν.map fun b => a + b).bias y = μ.bias y * ν.bias y := by
  simp only [bias, ex_bind, ex_map, dotProduct_add, bitSign_add, ex_const_mul, ex_mul_const]
theorem bias_sum [Finite κ] (μ : κ → Law (ι → ZMod 2)) (s : Finset κ) (y : ι → ZMod 2) :
    ((pi μ).map fun x => ∑ k ∈ s, x k).bias y = ∏ k ∈ s, (μ k).bias y := by
  simp only [bias, ex_map, dotProduct_sum]
  exact piling_up μ s fun _ x => y ⬝ᵥ x
theorem bias_pi (μ : ι → Law (ZMod 2)) (y : ι → ZMod 2) : (pi μ).bias y = ∏ i ∈ ones y, (μ i).ex fun b => bitSign b :=
  (bias_eq_ex_chi _ y).trans (ex_pi_prod_finset μ _ fun _ b => bitSign b)

variable [DecidableEq ι]

theorem ex_eq_sum_coeffAt_mul_bias (μ : Law (ι → ZMod 2)) (f : (ι → ZMod 2) → ℝ) :
    μ.ex f = ∑ y, coeffAt f y * μ.bias y := by
  simp only [bias, ← ex_const_mul, ← ex_sum, sum_coeffAt_mul_bitSign]
/-- A law is determined by its biases. -/
theorem ext_bias {μ ν : Law (ι → ZMod 2)} (h : ∀ y, μ.bias y = ν.bias y) : μ = ν :=
  ext' fun f => by simp only [ex_eq_sum_coeffAt_mul_bias _ f, h]
theorem bias_eq_coeffAt_mass (μ : Law (ι → ZMod 2)) (y) : μ.bias y = 2 ^ Fintype.card ι * coeffAt μ.mass y := by
  rw [bias, ex_eq_sum_mass, sum_mul_bitSign]
theorem mass_eq_sum_bias (μ : Law (ι → ZMod 2)) (x : ι → ZMod 2) :
    μ.mass x = (∑ y, μ.bias y * bitSign (y ⬝ᵥ x)) / 2 ^ Fintype.card ι := by
  simp only [bias_eq_coeffAt_mass, mul_assoc, ← mul_sum, sum_coeffAt_mul_bitSign]
  field_simp
theorem sum_bias_mul_bias (μ ν : Law (ι → ZMod 2)) :
    ∑ y, μ.bias y * ν.bias y = 2 ^ Fintype.card ι * ν.ex μ.mass := by
  simp only [μ.bias_eq_coeffAt_mass, mul_assoc, ← mul_sum, ← ex_eq_sum_coeffAt_mul_bias]
/-- Parseval's identity for a law. -/
theorem sum_bias_sq (μ : Law (ι → ZMod 2)) : ∑ y, μ.bias y ^ 2 = 2 ^ Fintype.card ι * μ.collision := by
  simp only [sq, sum_bias_mul_bias, collision]
/-- Vazirani's XOR lemma. -/
theorem statDist_unif_sq_le_sum_bias (μ : Law (ι → ZMod 2)) :
    (2 * statDist μ (unif (ι → ZMod 2))) ^ 2 ≤ ∑ y ∈ univ.erase 0, μ.bias y ^ 2 := by
  rw [sum_erase_eq_sub (mem_univ 0), sum_bias_sq]
  simpa using statDist_unif_sq_le_collision μ
theorem close_unif_of_sum_bias_sq_le {μ : Law (ι → ZMod 2)} (h : ∑ y ∈ univ.erase 0, μ.bias y ^ 2 ≤ ε) :
    Close (√ε / 2) μ (unif (ι → ZMod 2)) :=
  statDist_le_iff.1 ((le_div_iff₀' two_pos).2 (Real.le_sqrt_of_sq_le (μ.statDist_unif_sq_le_sum_bias.trans h)))

variable {μ : Law (ι → ZMod 2)}

/-- A law on `n` bits with bias `ε` is within `ε 2^(n/2) / 2` of uniform. -/
theorem SmallBias.close_unif (h : μ.SmallBias ε) (nonneg : 0 ≤ ε) :
    Close (√(2 ^ Fintype.card ι) * ε / 2) μ (unif (ι → ZMod 2)) := by
  rw [← Real.sqrt_sq nonneg, ← Real.sqrt_mul (by positivity)]
  refine close_unif_of_sum_bias_sq_le ((sum_le_sum fun y hy => (sq_abs _).ge.trans
    (pow_le_pow_left₀ (abs_nonneg _) (h y (ne_of_mem_erase hy)) 2)).trans ?_)
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg ε).trans_eq (by simp)
/-- A law of small bias fools every function whose Fourier coefficients have a small sum. -/
theorem SmallBias.abs_ex_sub_le (h : μ.SmallBias ε) (f : (ι → ZMod 2) → ℝ) :
    |μ.ex f - (unif (ι → ZMod 2)).ex f| ≤ (∑ y ∈ univ.erase 0, |coeffAt f y|) * ε := by
  rw [μ.ex_eq_sum_coeffAt_mul_bias, ← add_sum_erase _ _ (mem_univ 0), coeffAt_zero, bias_zero, mul_one,
    add_sub_cancel_left, sum_mul]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y hy =>
    (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (h y (ne_of_mem_erase hy)) (abs_nonneg _)))

end Law

theorem bias_unif (y : ι → ZMod 2) : (unif (ι → ZMod 2)).bias y = if y = 0 then 1 else 0 := ex_bitSign_dotProduct y
theorem Law.eq_unif_of_bias_eq_zero {μ : Law (ι → ZMod 2)} (h : ∀ y, y ≠ 0 → μ.bias y = 0) : μ = unif (ι → ZMod 2) := by
  classical
  exact Law.ext_bias fun y => by by_cases hy : y = 0 <;> simp [bias_unif, hy, h]
/-- The bias of Bernoulli noise under a test of weight `w` is `(1 - 2p)ʷ`. -/
theorem bias_bernoulli (h0 : 0 ≤ p) (h1 : p ≤ 1) (y : ι → ZMod 2) :
    (bernoulliBits ι p).bias y = (1 - 2 * p) ^ hammingNorm y := by
  rw [bernoulliBits, Law.bias_pi, ex_bernoulliBit_bitSign h0 h1, prod_const, card_ones]
theorem pr_bernoulli_dotProduct (h0 : 0 ≤ p) (h1 : p ≤ 1) (y : ι → ZMod 2) :
    ((bernoulliBits ι p).pr fun e => y ⬝ᵥ e = 1) = (1 - (1 - 2 * p) ^ hammingNorm y) / 2 := by
  linarith [bias_bernoulli h0 h1 y, (bernoulliBits ι p).bias_eq_pr y]
