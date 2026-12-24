import Mathlib

/-!
# The probabilistic method

Three objects in this folder are chosen at random: an expander, an erasure code, and labels for the rows of a matrix.
Each consists of independent uniform choices `ω i`, and has to avoid a list of bad events.
-/

noncomputable section

namespace RigidMatrices.SparseProgram

open Finset

variable {τ ι Ω : Type} [Fintype ι] [Fintype Ω] [Nonempty Ω]

/-- Markov's inequality and the union bound, for products of independent factors. -/
theorem exists_forall_prod_lt (T : Finset τ) (f : τ → ι → Ω → ℝ) (nonneg : ∀ t i ω, 0 ≤ f t i ω) {B : ℝ}
    (small : ∑ t ∈ T, ∏ i, (∑ ω, f t i ω) / Fintype.card Ω < B) :
    ∃ ω : ι → Ω, ∀ t ∈ T, ∏ i, f t i (ω i) < B := by
  classical
  by_contra! large
  have each (ω : ι → Ω) : B ≤ ∑ t ∈ T, ∏ i, f t i (ω i) := by
    obtain ⟨t, ht, le⟩ := large ω
    exact le.trans (single_le_sum (f := fun t => ∏ i, f t i (ω i)) (fun t _ => prod_nonneg fun i _ => nonneg ..) ht)
  have total := sum_le_sum fun ω (_ : ω ∈ univ) => each ω
  have pos : (0 : ℝ) < (Fintype.card Ω : ℝ) ^ Fintype.card ι := pow_pos (by exact_mod_cast Fintype.card_pos) _
  simp only [prod_div_distrib, prod_const, card_univ, ← sum_div, Fintype.prod_sum] at small
  rw [div_lt_iff₀ pos, sum_comm] at small
  simp only [sum_const, card_univ, Fintype.card_fun, nsmul_eq_mul, Nat.cast_pow] at total
  linarith

/-- **The Chernoff bound, with a union bound.** If for each `t` we expect at most `μ / z` of the choices to be bad,
then they can be made so that for each `t` fewer than `j` are bad. -/
theorem exists_few_bad [DecidableEq Ω] (T : Finset τ) (bad : τ → ι → Finset Ω) (z μ j : ℕ) (one_le : 1 ≤ z)
    (rare : ∀ t ∈ T, z * ∑ i, #(bad t i) ≤ μ * Fintype.card Ω) (few : #T * 4 ^ μ < z ^ j) :
    ∃ ω : ι → Ω, ∀ t ∈ T, #{i | ω i ∈ bad t i} < j := by
  have pos : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  let f (t : τ) (i : ι) (ω : Ω) : ℝ := if ω ∈ bad t i then z else 1
  have nonneg (t i ω) : 0 ≤ f t i ω := by
    dsimp only [f]
    split_ifs <;> positivity
  have factor (t i) : (∑ ω, f t i ω) / Fintype.card Ω ≤ Real.exp (z * #(bad t i) / Fintype.card Ω) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [div_add_one pos.ne']
    refine div_le_div_of_nonneg_right ?_ pos.le
    calc ∑ ω, f t i ω ≤ ∑ ω, ((if ω ∈ bad t i then (z : ℝ) else 0) + 1) :=
          sum_le_sum fun ω _ => by dsimp only [f]; split_ifs <;> linarith
      _ = _ := by simp [sum_add_distrib, mul_comm]
  have product (t) (ht : t ∈ T) : ∏ i, (∑ ω, f t i ω) / Fintype.card Ω ≤ 4 ^ μ :=
    calc _ ≤ ∏ i, Real.exp (z * #(bad t i) / Fintype.card Ω) :=
          prod_le_prod₀ (fun i _ => div_nonneg (sum_nonneg fun ω _ => nonneg ..) pos.le) fun i _ => factor t i
      _ ≤ Real.exp (μ * 1) := by
          rw [← Real.exp_sum, Real.exp_le_exp, ← sum_div, ← mul_sum, mul_one, div_le_iff₀ pos]
          exact_mod_cast rare t ht
      _ ≤ 4 ^ μ := by
          rw [Real.exp_nat_mul]
          exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_three]) μ
  obtain ⟨ω, good⟩ := exists_forall_prod_lt T f nonneg (B := (z : ℝ) ^ j) <| (sum_le_sum product).trans_lt <| by
    rw [sum_const, nsmul_eq_mul]
    exact_mod_cast few
  refine ⟨ω, fun t ht => ?_⟩
  have lt := good t ht
  simp only [f, ← prod_filter, prod_const] at lt
  by_contra! many
  exact absurd (pow_le_pow_right₀ (by exact_mod_cast one_le : (1 : ℝ) ≤ z) many) (not_le.2 lt)

end RigidMatrices.SparseProgram
