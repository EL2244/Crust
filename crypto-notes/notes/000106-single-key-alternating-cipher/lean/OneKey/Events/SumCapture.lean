import OneKey.Words
import OneKey.Events.Discrepancy
import Shared.LinearAlgebra.OperatorNormBounds

/-!
# A sum-capture theorem for keyed permutations

The matrix of an entry counts, for each `a` and `b`, the keys under which the entry leads from `a` to `b`. If the keyed
permutations on either side have small multiplicity, then all four of its marginals are small.
-/

namespace OneKey
open Cryptography Equiv Finset

variable {ι K X α : Type} [Fintype ι] [DecidableEq ι] [Fintype K] [Fintype X] [DecidableEq X]

/-- The number of ways to get from `V` to `U` through an entry of `Q`, summed over all keys. -/
def captured (ψ ψ' : K → Perm X) (V : Finset X) (Q : Finset (X × X)) (U : Finset X) : ℕ :=
  ∑ k, #{e ∈ Q | (ψ k).symm e.1 ∈ V ∧ ψ' k e.2 ∈ U}

namespace Events

/-- The number of keys under which the entry `e` leads from `a` to `b`. -/
noncomputable def routes (ψ ψ' : K → Perm X) (e : X × X) : Matrix X X ℝ :=
  .of fun a b => ∑ k, (if ψ k a = e.1 then 1 else 0) * if ψ' k e.2 = b then 1 else 0

omit [Fintype X] in
theorem sum_ite_apply_eq (π : Perm X) (u : X) (V : Finset X) :
    (∑ a ∈ V, if π a = u then (1 : ℝ) else 0) = if π.symm u ∈ V then 1 else 0 := by
  simp only [← eq_symm_apply, sum_ite_eq']

omit [Fintype X] in
theorem captured_eq (ψ ψ' : K → Perm X) (V : Finset X) (Q : Finset (X × X)) (U : Finset X) :
    (captured ψ ψ' V Q U : ℝ) = ∑ e ∈ Q, total V U (routes ψ ψ' e) := by
  simp only [captured, card_filter, Nat.cast_sum, total, routes, Matrix.of_apply, sum_comm (t := (univ : Finset K)),
    ← mul_sum, ← sum_mul, sum_ite_eq, sum_ite_apply_eq]
  exact sum_congr rfl fun k _ => sum_congr rfl fun e _ => by split_ifs <;> simp_all

theorem flat_routes {μ : ℕ} {ψ ψ' : K → Perm X} (hψ : Multiplicity ψ μ) (hψ' : Multiplicity ψ' μ) :
    Flat (routes ψ ψ') μ := by
  have few {φ : K → Perm X} (h : Multiplicity φ μ) (v u : X) : (∑ k, if φ k v = u then (1 : ℝ) else 0) ≤ μ := by
    rw [sum_boole]
    exact Nat.cast_le.2 (h v u)
  have nonneg (e : X × X) (a b : X) : 0 ≤ routes ψ ψ' e a b := sum_nonneg fun k _ => by split_ifs <;> norm_num
  have coeff (u v a b : X) :
    routes ψ ψ' (u, v) a b = ∑ k, (if ψ k a = u then 1 else 0) * if ψ' k v = b then 1 else 0 := rfl
  have norm (e : X × X) (a b : X) : ‖routes ψ ψ' e a b‖ = routes ψ ψ' e a b := abs_of_nonneg (nonneg e a b)
  refine ⟨nonneg, fun (u, v) => Matrix.opNorm_le_of_row_col_sums μ.cast_nonneg (fun a => ?_) fun b => ?_, fun u a b => ?_,
    fun v a b => ?_⟩
  -- Summing over any one of `a`, `u`, `v` and `b` removes one of the two conditions on the key.
  all_goals
    simp only [↓norm, coeff, sum_comm (t := (univ : Finset K)), ← mul_sum, ← sum_mul, sum_ite_eq, sum_ite_apply_eq,
      mem_univ, ite_true, mul_one, one_mul, few hψ, few hψ']

end Events

/-- **Sum-capture** (Theorem 8.5). The bound holds for all sets `V` and `U` at once, so they may be chosen with hindsight. -/
theorem sum_capture {n μ : ℕ} (hX : Fintype.card X = 2 ^ n) {D : QueryAlg (ι × Bool × X) X α} {budget : ι → ℕ}
    (hD : Within D budget) (σ : Letter ι) (few : 4 * budget σ.1 ≤ 2 ^ n) {ψ ψ' : K → Perm X}
    (hψ : Multiplicity ψ μ) (hψ' : Multiplicity ψ' μ) :
    ((unif (World ι X)).pr fun ω => ∃ V U : Finset X,
      μ * (4 * budget σ.1 * #V * #U / (3 * 2 ^ n) + 4 * √(n * budget σ.1 * #V * #U)) <
        captured ψ ψ' V (table (history D ω) σ) U) ≤ 2 * 2 ^ n * Real.exp (-2 * n) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · exact (Law.pr_le_one _ _).trans (by norm_num)
  have size : (Fintype.card X : ℝ) = 2 ^ n := by exact_mod_cast hX
  have few : (4 : ℝ) * budget σ.1 ≤ 2 ^ n := by exact_mod_cast few
  have bound := (Events.flat_routes hψ hψ').discrepancy σ μ.cast_nonneg hD (N' := 3 * 2 ^ n / 4) (t := 2 * √n)
    (by positivity) (by linarith) (mul_pos two_pos (Real.sqrt_pos.2 (Nat.cast_pos.2 hn)))
  refine le_trans ?_ (bound.trans_eq ?_)
  · refine Law.pr_mono _ fun ω ⟨V, U, heavy⟩ => ⟨V, U, ?_⟩
    rw [← Events.captured_eq]
    refine lt_of_eq_of_lt ?_ heavy
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), div_div_eq_mul_div]
    ring
  · rw [size, mul_pow, Real.sq_sqrt n.cast_nonneg]
    congr 2
    ring

end OneKey
