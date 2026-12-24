import PartitionRank.Main
import PartitionRank.Consequences.Polarization
import PartitionRank.Consequences.Gowers
import Shared.Algebra.MvPolynomial.Homogeneous

/-!
# Biased polynomials (Corollary 8.2)

The `2^k`-th power of the Gowers norm of `χ ∘ P` is the bias of the multilinear form of `P`. Theorem 1.1 writes that
form as a short sum of products, and setting all its arguments equal does the same for the top-degree part of `P`.
-/

namespace PartitionRank

open Finset MvPolynomial
open scoped BigOperators

variable {K : Type} [Field K] [Fintype K] {k n m : ℕ} {P : MvPolynomial (Fin n) K} {χ : AddChar K ℂ}

theorem gowersNorm_pow_eq_bias (hk : k ≥ 2) (hχ : χ ≠ 1) (degree : P.totalDegree ≤ k) :
    gowersNorm k (fun x => χ (eval x P)) ^ 2 ^ k = bias (polarization k P) := by
  have := Fin.nontrivial_iff_two_le.2 hk
  simp only [gowersNorm_pow, gowersMean_phase, iteratedDifference_eq_polarization degree, Fintype.expect_const]
  rw [← bias_eq_expect _ hχ, Complex.norm_of_nonneg (bias_pos _).le]

/-- Set all arguments equal and divide by `k!`. The two sides agree as functions, and hence as polynomials, because the
field has more than `k` elements. -/
theorem IsSumOfProducts.diagonal (h : IsSumOfProducts (polarization k P) m) (char : k < ringChar K) :
    IsSumOfLowerProducts k (homogeneousComponent k P) m := by
  obtain ⟨Q, hQ, sum⟩ := h
  choose S a b hS hS' product using hQ
  choose A hA valueA using fun j => exists_diagonal (a j)
  choose B hB valueB using fun j => exists_diagonal (b j)
  simp only [Fintype.card_coe] at hA hB
  have total (j) : (S j).card + (S j)ᶜ.card = k := by simp
  have unit : (k.factorial : K) ≠ 0 := by
    rw [Ne, ringChar.spec, (CharP.char_is_prime K (ringChar K)).dvd_factorial]
    omega
  have room : k < Fintype.card K :=
    char.trans_le (Nat.le_of_dvd Fintype.card_pos (ringChar.dvd (FiniteField.cast_card_eq_zero K)))
  refine ⟨fun j => C (k.factorial : K)⁻¹ * A j, B, fun j => ?_, sub_eq_zero.1 ?_⟩
  · have := (hS j).card_pos
    have := (hS' j).card_pos
    have := total j
    exact ⟨(S j).card, by omega, (S j)ᶜ.card, by omega, this, (hA j).C_mul _, hB j⟩
  refine eq_zero_of_eval_zero_at_prod_finset _ (fun _ => univ) (fun i => ?_) fun x _ => ?_
  · refine ((degreeOf_le_totalDegree _ i).trans (IsHomogeneous.totalDegree_le ?_)).trans_lt room
    exact (homogeneousComponent_isHomogeneous k P).sub
      (.sum _ _ _ fun j _ => by simpa only [total] using ((hA j).C_mul (k.factorial : K)⁻¹).mul (hB j))
  · have := sum fun _ => x
    simp only [polarization_diagonal, product, restrict_def, valueA, valueB] at this
    simp only [map_sub, map_sum, map_mul, eval_C, mul_assoc, ← mul_sum, ← this, inv_mul_cancel_left₀ unit, sub_self]

/-- The inner product of two uniform vectors has bias `q^(-m)`, however they are shifted. -/
theorem expect_dotProduct (hχ : χ ≠ 1) (a b : Fin m → K) :
    𝔼 w : (Fin m → K) × (Fin m → K), χ ((a + w.1) ⬝ᵥ (b + w.2)) = ((Fintype.card K : ℂ) ^ m)⁻¹ := by
  classical
  refine (Fintype.expect_equiv (.addLeft (a, b)) _ (fun w => χ (w.1 ⬝ᵥ w.2)) fun _ => rfl).trans ?_
  simp [Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type, (AddChar.IsPrimitive.of_ne_one hχ).sum_dotProduct]

/-- If the top-degree part of `P` is `A · B`, then `P - (A + v) · (B + u)` has lower degree for all constant vectors
`u` and `v`. On average, it has correlation `q^(-m)` with `P`. -/
theorem IsSumOfLowerProducts.exists_correlation (h : IsSumOfLowerProducts k (homogeneousComponent k P) m) (hk : 0 < k)
    (hχ : χ ≠ 1) (degree : P.totalDegree ≤ k) : ∃ P' : MvPolynomial (Fin n) K, P'.totalDegree < k ∧
      ((Fintype.card K : ℝ) ^ m)⁻¹ ≤ ‖𝔼 x, χ (eval x P - eval x P')‖ := by
  obtain ⟨A, B, homogeneous, top⟩ := h
  let P' (w : (Fin m → K) × (Fin m → K)) := P - ∑ j, (A j + C (w.1 j)) * (B j + C (w.2 j))
  have lower (w) : (P' w).totalDegree ≤ k - 1 := by
    have : P' w = ∑ i ∈ range k, homogeneousComponent i P - ∑ j, (C (w.2 j) * A j + C (w.1 j) * (B j + C (w.2 j))) := by
      have parts := sum_homogeneousComponent_of_le degree
      rw [sum_range_succ, top] at parts
      simp only [P', add_mul, mul_add, sum_add_distrib, mul_comm (A _) (C _)]
      linear_combination -parts
    rw [this]
    refine totalDegree_sub_le (totalDegree_finsetSum_le fun i hi => ?_) (totalDegree_finsetSum_le fun j _ => ?_)
    · exact (homogeneousComponent_isHomogeneous i P).totalDegree_le.trans (Nat.le_sub_one_of_lt (mem_range.1 hi))
    · obtain ⟨a, ha, b, hb, -, hA, hB⟩ := homogeneous j
      exact totalDegree_add_le ((hA.C_mul _).totalDegree_le.trans (by omega))
        ((totalDegree_C_mul_le ..).trans (totalDegree_add_le (hB.totalDegree_le.trans (by omega)) (by simp)))
  let correlation (w) := 𝔼 x, χ (eval x P - eval x (P' w))
  have average : 𝔼 w, correlation w = ((Fintype.card K : ℂ) ^ m)⁻¹ := by
    refine (expect_comm ..).trans ((expect_congr rfl fun x _ => ?_).trans (Fintype.expect_const _))
    simpa [P', map_sum, dotProduct] using expect_dotProduct hχ (fun j => eval x (A j)) fun j => eval x (B j)
  obtain ⟨w, -, best⟩ := exists_le_of_le_expect univ_nonempty (RCLike.norm_expect_le (K := ℂ) (f := correlation))
  exact ⟨P' w, (lower w).trans_lt (by omega), le_of_eq_of_le (by simp [average]) best⟩

theorem inverse_theorem_for_phases : InverseTheoremForPhases := by
  intro k hk K _ _ char χ hχ n P degree
  have := Fin.nontrivial_iff_two_le.2 hk
  have short := main k hk K _ (polarization k P)
  have top := IsSumOfProducts.diagonal (partition_rank_is_attained k hk K _ (polarization k P)).1 char
  obtain ⟨P', lower, correlates⟩ := top.exists_correlation (by omega) hχ degree
  rw [gowersNorm_pow_eq_bias hk hχ degree]
  refine ⟨bias_pos _, ⟨_, by rwa [one_div, Real.logb_inv], top⟩, P', lower, le_trans ?_ correlates⟩
  rw [← rpow_neg_arank, ← Real.rpow_mul (card_pos K).le, ← Real.rpow_natCast, ← Real.rpow_neg (card_pos K).le,
    Real.rpow_le_rpow_left_iff (one_lt_card K)]
  linarith

theorem biased_polynomials : BiasedPolynomials := by
  intro k hk K _ _ char χ hχ n P degree r biased
  obtain ⟨-, ⟨m, short, sum⟩, -⟩ := inverse_theorem_for_phases k hk K char χ hχ n P degree
  have pos := Real.rpow_pos_of_pos (card_pos K) (-r)
  have := Real.logb_le_logb_of_le (one_lt_card K) (pow_pos pos _)
    ((pow_le_pow_left₀ pos.le biased _).trans (norm_expect_pow_le k _))
  rw [Real.logb_pow, Real.logb_rpow (card_pos K) (one_lt_card K).ne'] at this
  rw [one_div, Real.logb_inv] at short
  push_cast at this
  exact ⟨m, by linarith [mul_le_mul_of_nonneg_left this (constant_pos hk).le], sum⟩

end PartitionRank
