import ShallowCiphers.Imported.Isolation
import Shared.LinearAlgebra.Estimates
import Shared.Probability.Fourier.Bias

/-! # A shallow shift that moves a set of tables away from itself

By the isolation lemma, the indicator of a random affine subspace has an odd number of ones in any given set of points
with probability Ω(1/μ). A sum of O(μ) such indicators, each included with probability 1/2, therefore has bias at most
1/2, and it has depth O(log μ). By Parseval's identity, shifting by this sum makes any set of tables overlap itself in
little more than half. -/

noncomputable section
namespace ShallowCiphers
open Complexity Cryptography

/-- One indicator, included with probability 1/2. -/
theorem exists_slightly_unbiased (μ : ℕ) : ∃ D : Law (Table μ),
    (∀ f ∈ D.support, HasDepth f (2 * μ.log2 + 4)) ∧ D.SmallBias (1 - 1 / (8 * (μ + 1) : ℕ)) := by
  obtain ⟨equations, isolates⟩ := isolation μ
  refine ⟨(unif Bool).bind fun included => bif included then equations.map solutions else .pure 0, fun f drawn => ?_,
    fun W nonzero => ?_⟩
  · obtain rfl | ⟨h, -, rfl⟩ : f = 0 ∨ ∃ h ∈ equations.support, solutions h = f := by simpa using drawn
    exacts [.const 0, hasDepth_solutions.comp_proj (f := fun x => (h, x)) (by fun_prop)]
  · have often := isolates W nonzero
    have bounded := equations.pr_le_one fun h => W ⬝ᵥ solutions h = 1
    rw [Law.bias_bind, ex_unif_bool, Bool.cond_false, Bool.cond_true, Law.bias_pure, dotProduct_zero, bitSign_zero, Law.bias_eq_pr,
      Law.pr_map, abs_of_nonneg (by linarith)]
    push_cast
    linarith

/-- Biases multiply, so the sum of 8(μ + 1) independent copies has bias at most 1/2. -/
theorem exists_small_bias (μ : ℕ) :
    ∃ D : Law (Table μ), (∀ f ∈ D.support, HasDepth f (3 * μ.log2 + 8)) ∧ D.SmallBias (1 / 2) := by
  obtain ⟨D, shallow, bias⟩ := exists_slightly_unbiased μ
  set K := 8 * (μ + 1)
  refine ⟨(D.iid (Fin K)).map fun f => ∑ i, f i, fun _ drawn => ?_, fun W nonzero => ?_⟩
  · obtain ⟨f, each, rfl⟩ := Law.mem_support_map.1 drawn
    have few : μ < 2 ^ (μ.log2 + 1) := Nat.lt_log2_self
    exact ((HasDepth.sum (k := μ.log2 + 4) (by rw [Fintype.card_fin, pow_add]; omega) fun i =>
      shallow _ (Law.mem_support_pi.1 each i)).mono (by omega)).congr fun x => Finset.sum_apply ..
  · have pos : (1 : ℝ) ≤ K := Nat.one_le_cast.2 (by omega)
    calc _ = |D.bias W| ^ K := by rw [Law.bias_sum, Fin.prod_const, abs_pow]
      _ ≤ (1 - 1 / K) ^ K := pow_le_pow_left₀ (abs_nonneg _) (bias W nonzero) K
      _ ≤ (1 + K * (1 / K) : ℝ)⁻¹ := Real.one_sub_pow_le_inv (by positivity) (div_le_self zero_le_one pos) K
      _ = 1 / 2 := by rw [mul_one_div_cancel (by positivity)]; norm_num

/-- A set of density a meets one of its shallow shifts in density at most (a² + a)/2. -/
theorem exists_shallow_shift {μ : ℕ} (A : Table μ → Prop) : ∃ s : Table μ, HasDepth s (3 * μ.log2 + 8) ∧
    (unif (Table μ)).pr (fun f => A f ∧ A (f + s)) ≤ ((unif (Table μ)).pr A ^ 2 + (unif (Table μ)).pr A) / 2 := by
  classical
  obtain ⟨D, shallow, bias⟩ := exists_small_bias μ
  obtain ⟨s, drawn, average⟩ := D.exists_mem_le_ex fun s => (unif (Table μ)).pr fun f => A f ∧ A (f + s)
  refine ⟨s, shallow s drawn, average.trans ?_⟩
  let g (f : Table μ) : ℝ := if A f then 1 else 0
  have overlap (s : Table μ) :
      (unif (Table μ)).pr (fun f => A f ∧ A (f + s)) = ∑ W, Cube.coeffAt g W ^ 2 * bitSign (W ⬝ᵥ s) := by
    simp only [sq, ← Cube.ex_mul_comp_add, Law.pr_eq, g, ite_zero_mul_ite_zero, mul_one]
  have parseval : ∑ W, Cube.coeffAt g W ^ 2 = (unif (Table μ)).pr A := by simpa using (overlap 0).symm
  calc _ = ∑ W, Cube.coeffAt g W ^ 2 * D.bias W := by simp only [overlap, Law.ex_sum, Law.ex_const_mul, Law.bias]
    _ ≤ ∑ W, ((if W = 0 then Cube.coeffAt g W ^ 2 else 0) + Cube.coeffAt g W ^ 2) / 2 := by
      refine Finset.sum_le_sum fun W _ => ?_
      split_ifs with zero
      · simp [zero]
      · nlinarith [le_of_abs_le (bias W zero), sq_nonneg (Cube.coeffAt g W)]
    _ = _ := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, Fintype.sum_ite_eq', parseval, Cube.coeffAt_zero, ← Law.pr_eq]

end ShallowCiphers
