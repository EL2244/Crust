import Shared.Algebra.Polynomial.Lagrange
import Shared.LinearAlgebra.Binomial
import Shared.LinearAlgebra.MarkovCoefficients
import Shared.LinearAlgebra.Numerical

/-!
# Reading coefficients off values

Each coefficient of a polynomial of degree at most `K` is a fixed combination of its values at the points `(j / K) ^ 2`. The
weights are the coefficients of Lagrange's basis, and they are of size `2 ^ O(K)`. This is the source of the exponential cost.
-/

noncomputable section
namespace StatisticalDifference
open Finset Polynomial
open scoped Nat

/-- A polynomial that is bounded on `[-1, 1]` has coefficients of size `2 ^ O(degree)`. -/
theorem abs_coeff_le_mul_three_pow {p : ℝ[X]} {n : ℕ} {M : ℝ} (degree : p.natDegree ≤ n)
    (bounded : ∀ x, |x| ≤ 1 → |p.eval x| ≤ M) (k : ℕ) : |p.coeff k| ≤ M * 3 ^ n := calc
  |p.coeff k| ≤ ∑ j ∈ range (k + 1), |p.coeff j| :=
    single_le_sum (f := fun j => |p.coeff j|) (fun _ _ => abs_nonneg _) (self_mem_range_succ k)
  _ ≤ M * Real.exp n := sum_abs_coeff_le_of_bounded degree (fun x hx => bounded x (abs_le.2 hx)) _
  _ ≤ M * 3 ^ n := by
    rw [← mul_one (n : ℝ), Real.exp_nat_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos 1).le (by numerical) n)
      ((abs_nonneg _).trans (bounded 0 (by simp)))

/-- The points of interpolation. -/
def squareNode (K : ℕ) (j : Fin (K + 1)) : ℚ := ((j : ℕ) / K) ^ 2

/-- The weight of the value at point `j` in the coefficient of degree `k`. -/
def lagrangeCoeff (K : ℕ) (j : Fin (K + 1)) (k : ℕ) : ℚ := (Lagrange.basis univ (squareNode K) j).coeff k

variable {K : ℕ}

theorem sum_lagrangeCoeff (pos : 0 < K) {i : ℕ} (le : i ≤ K) (k : ℕ) :
    ∑ j : Fin (K + 1), lagrangeCoeff K j k * ((j : ℕ) / K : ℝ) ^ (2 * i) = if k = i then 1 else 0 := by
  have distinct : Set.InjOn (squareNode K) (univ : Finset (Fin (K + 1))) := fun a _ b _ h => by
    rw [squareNode, squareNode, pow_left_inj₀ (by positivity) (by positivity) two_ne_zero,
      div_left_inj' (Nat.cast_ne_zero.2 pos.ne')] at h
    exact Fin.ext (Nat.cast_injective h)
  have interpolation := congrArg (Rat.cast (K := ℝ)) <| Lagrange.coeff_eq_sum_basis (f := X ^ i) distinct
    (by rw [card_univ, Fintype.card_fin]; exact mem_degreeLT.1 (mem_degreeLT_succ.2 ((natDegree_X_pow_le i).trans le))) k
  simp only [coeff_X_pow, apply_ite (Rat.cast (K := ℝ)), eval_pow, eval_X] at interpolation
  push_cast at interpolation
  exact (sum_congr rfl fun j _ => by rw [mul_comm]; simp [lagrangeCoeff, pow_mul, squareNode]).trans interpolation.symm

private theorem prod_distance (j m : ℕ) : ∏ i ∈ range (j + m + 1), (if i = j then 1 else |(j - i : ℝ)|) = j ! * m ! := by
  induction m with
  | zero =>
    induction j with
    | zero => simp
    | succ j ih =>
      rw [prod_range_succ', ite_eq_right j.succ_ne_zero.symm, Nat.cast_zero, sub_zero, Nat.abs_cast]
      simp only [add_zero, Nat.add_right_cancel_iff, Nat.cast_succ, add_sub_add_right_eq_sub] at ih ⊢
      rw [ih, Nat.factorial_succ]
      push_cast
      ring
  | succ m ih =>
    rw [prod_range_succ, ← add_assoc, ih, ite_eq_right (by omega), Nat.factorial_succ]
    push_cast
    rw [abs_of_nonpos (by linarith [m.cast_nonneg (α := ℝ)])]
    ring

/-- The distances from one of `0, …, K` to the others are `Ω(K)` on geometric average. -/
theorem pow_le_prod_distance (j : Fin (K + 1)) : (K / 6 : ℝ) ^ K ≤ ∏ i ∈ univ.erase j, |((j : ℕ) - (i : ℕ) : ℝ)| := by
  have product := prod_distance j (K - j)
  rw [Nat.add_sub_cancel' j.is_le, ← Fin.prod_univ_eq_prod_range, ← mul_prod_erase _ _ (mem_univ j), ite_eq_left rfl, one_mul,
    prod_congr rfl fun i hi => ite_eq_right (Fin.val_ne_of_ne (ne_of_mem_erase hi))] at product
  have binomial : K ! ≤ 2 ^ K * ((j : ℕ)! * (K - j)!) := by
    rw [← Nat.choose_mul_factorial_mul_factorial j.is_le, mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.choose_le_two_pow ..)
  rw [product, show (K / 6 : ℝ) = K / 3 / 2 by ring, div_pow, div_le_iff₀' (by positivity)]
  calc (K / 3 : ℝ) ^ K ≤ (K / Real.exp 1) ^ K :=
        pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left K.cast_nonneg (Real.exp_pos 1) (by numerical)) K
    _ ≤ K ! := Nat.div_exp_one_pow_le_factorial K
    _ ≤ _ := by exact_mod_cast binomial

/-- On `[-1, 1]`, Lagrange's basis is at most `72 ^ K`. -/
theorem abs_basis_le (pos : 0 < K) (j : Fin (K + 1)) {u : ℝ} (hu : |u| ≤ 1) :
    |∏ i ∈ univ.erase j, (u - squareNode K i) / (squareNode K j - squareNode K i)| ≤ 72 ^ K := by
  have K0 : (0 : ℝ) < K := Nat.cast_pos.2 pos
  have factor (i) (hi : i ∈ univ.erase j) :
      |(u - squareNode K i) / (squareNode K j - squareNode K i)| ≤ 2 * K ^ 2 / |((j : ℕ) - (i : ℕ) : ℝ)| ^ 2 := by
    have i0 := (i : ℕ).cast_nonneg (α := ℝ)
    have j0 := (j : ℕ).cast_nonneg (α := ℝ)
    have apart : 0 < |((j : ℕ) - (i : ℕ) : ℝ)| :=
      abs_pos.2 (sub_ne_zero.2 (Nat.cast_injective.ne (Fin.val_ne_of_ne (ne_of_mem_erase hi).symm)))
    have inside : ((i : ℕ) / K : ℝ) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one K0).2 (Nat.cast_le.2 i.is_le))
    simp only [squareNode]
    push_cast
    rw [abs_div, ← div_div_eq_mul_div]
    refine div_le_div₀ zero_le_two (abs_le.2 ⟨by linarith [(abs_le.1 hu).1], ?_⟩) (by positivity) ?_
    · linarith [(abs_le.1 hu).2, sq_nonneg ((i : ℕ) / K : ℝ)]
    · rw [div_pow, div_pow, ← sub_div, abs_div, abs_of_pos (pow_pos K0 2), sq_sub_sq, abs_mul, sq |_|]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (abs_le_abs (by linarith) (by linarith)) apart.le)
        (sq_nonneg _)
  rw [abs_prod]
  refine (prod_le_prod₀ (fun _ _ => abs_nonneg _) factor).trans ?_
  rw [prod_div_distrib, prod_const, prod_pow, card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin, Nat.add_sub_cancel]
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ (by positivity) (pow_le_prod_distance j) 2)).trans_eq ?_
  rw [← pow_mul, pow_mul', ← div_pow]
  congr 1
  field_simp
  norm_num

theorem sum_abs_lagrangeCoeff_le (pos : 0 < K) (k : ℕ) : ∑ j, |(lagrangeCoeff K j k : ℝ)| ≤ 512 ^ K := by
  have each (j : Fin (K + 1)) : |(lagrangeCoeff K j k : ℝ)| ≤ 72 ^ K * 3 ^ K := by
    have := abs_coeff_le_mul_three_pow (p := (Lagrange.basis univ (squareNode K) j).map (Rat.castHom ℝ)) (n := K) (M := 72 ^ K)
      (natDegree_map_le.trans (by rw [Lagrange.basis_eq_C_mul_nodal]; exact (natDegree_C_mul_le ..).trans (by simp)))
      (fun u hu => by
        simpa [Lagrange.basis, Lagrange.basisDivisor, Polynomial.map_prod, eval_prod, inv_mul_eq_div] using
          abs_basis_le pos j hu) k
    rwa [coeff_map] at this
  calc _ ≤ ∑ _j : Fin (K + 1), (72 : ℝ) ^ K * 3 ^ K := sum_le_sum fun j _ => each j
    _ ≤ 2 ^ K * (72 ^ K * 3 ^ K) := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.lt_two_pow_self) (by positivity)
    _ ≤ 512 ^ K := by
      rw [← mul_pow, ← mul_pow]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) K

end StatisticalDifference
