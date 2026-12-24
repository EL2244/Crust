import ShamirLeakage.Inverse.LinearTerms
import ShamirLeakage.Inverse.SelectPair
import ShamirLeakage.Inverse.Statement
import ShamirLeakage.Relations.Correct

/-!
# From the expansion to the inverse statement (Proposition 14.3)

Remove `k / 8` parties by taking derivatives. The expansion for the remaining parties shows that one pair carries the
average of the derivatives. Its linear terms are recovered by Fourier analysis, and the removed parties are put back.
-/

namespace ShamirLeakage

open Finset Polynomial

namespace Inverse

variable {p : ℕ} [Fact p.Prime] {I U : Finset (ZMod p)} {d k C : ℕ} {ψ : ZMod p → ZMod p → ℂ}

/-- With at most `k` parties the shares are independent, and the trivial relation will do. -/
theorem trivial_correlates (few : #I ≤ k) (hC : 1 ≤ C) {A : ℕ} (hA : 6 * C ≤ A) (hψ : ∀ z x, ‖ψ z x‖ ≤ 1)
    (large : 2⁻¹ ^ (C * k) ≤ ‖productMean I k ψ‖) :
    #{z ∈ I | ‖corr (ψ z) ((Relation.trivial I d k).poly z)‖ < 2⁻¹ ^ A} ≤ k / 6 := by
  rw [productMean_of_card_le few, ← Relation.term_trivial (d := d) (k := k)] at large
  have weak := (Nat.mul_le_mul_right _ hA).trans (Relation.card_uncorrelated_le _ hψ large A)
  simp only [Relation.trivial_modulus, eval_one, ne_eq, one_ne_zero, not_false_eq_true, true_and] at weak
  exact (Nat.le_div_iff_mul_le (by norm_num)).2 (Nat.le_of_mul_le_mul_left (by linarith) hC)

/-- A pair and its linear terms give a relation, once the removed parties are given suitable polynomials. -/
theorem Pair.exists_relation (P : Pair (I \ U) (vanishing U) d k (k / 200)) (hU : U ⊆ I) {ξ : ZMod p → ZMod p}
    (linear : Orthogonal (I \ U) ξ (vanishing U * P.modulus) (k - k / 200)) :
    ∃ ρ : Relation I (d + 1) k, ∀ z ∉ U, ρ.poly z = P.R z + monomial 1 (ξ z) := by
  have orthogonal (j) : Orthogonal (I \ U) (fun z => (P.R z + monomial 1 (ξ z)).coeff j) (vanishing U * P.modulus)
      (j * k - k / 200) := by
    obtain rfl | ne := eq_or_ne 1 j
    · simpa [P.no_linear_term] using linear
    · simpa [coeff_monomial, ne] using P.orthogonal_R j
  obtain ⟨ρ, -, -, entries⟩ := exists_corrected_relation (k := k) hU
    (fun z => (P.isPhase_R z).add (.monomial le_rfl d.succ_pos (ξ z))) P.modulus_ne_zero
    (by have := P.modulus_le; omega) le_rfl fun j => ((orthogonal j).of_subset sdiff_subset fun z hz hq =>
      mem_sdiff.2 ⟨hz, fun mem => hq (by simp [mem])⟩).mono (mul_comm _ _).dvd (by omega)
  exact ⟨ρ, entries⟩

/-- The threshold of the inverse statement is low enough for the linear terms to be found. -/
theorem threshold_lt {n : ℕ} (hC : 1 ≤ C) (hn : n ≤ (d + 1) * k) :
    (2 : ℝ) ^ n * (2⁻¹ ^ (240 * C * (d + 1 + 1))) ^ (k / 40 + 1) < 2⁻¹ ^ ((2 * C + 1) * k) := by
  rw [← pow_mul]
  refine (two_pow_mul_half_pow_le (c := (2 * C + 1) * k + 1) ?_).trans_lt
    (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.lt_succ_self _))
  linarith [Nat.mul_le_mul_left (C * (d + 2)) (by omega : k + 1 ≤ 40 * (k / 40 + 1)),
    Nat.mul_le_mul_right ((d + 2) * k) hC, (C * d * k).zero_le, (C * k).zero_le, (C * d).zero_le]

end Inverse

open Inverse

/-- **Proposition 14.3.** The expansion gives the inverse statement for `k / 8` more parties and one more degree. -/
theorem inverse_of_expansion :
    ForLargeK fun d C k => 1 ≤ C → ExpansionHolds d (2 * C + 2 : ℕ) k → InverseHolds (d + 1) C k := by
  for_large_k [exists_large_pair, .le fun d _ => 1000 * (d + 1)]
  intro d C k ⟨select, hk⟩ hC expansion p _ I config ψ hψ large
  obtain few | many := le_or_gt #I k
  · exact ⟨_, trivial_correlates few hC (by linarith [(C * d).zero_le]) hψ large⟩
  -- Remove the parties of `U`, by taking derivatives.
  obtain ⟨U, hU, size⟩ := exists_subset_card_eq (s := I) (n := k / 8) (by omega)
  have rest := card_sdiff_add_card_eq_card hU
  have setting : Setting (I \ U) (vanishing U) d k :=
    ⟨⟨by linarith [config.card_le], by linarith [config.card_lt], config.lt_prime⟩, vanishing_ne_zero U, by simpa,
      by simp, hk⟩
  have squared : 2⁻¹ ^ (2 * C * k) ≤ ‖𝔼 h ∼ directions (vanishing U) k, productMean (I \ U) k (derivatives ψ h)‖ := by
    rw [mul_assoc, pow_mul']
    exact (pow_le_pow_left₀ (by positivity) large 2).trans (sq_le_mean_derivatives hU size hψ)
  -- Integrate the relations of the derivatives.
  obtain ⟨P, average⟩ := select expansion p _ _ setting ψ hψ squared
  -- Find the linear terms.
  obtain ⟨ξ, linear, weak⟩ :=
    setting.exists_linear_terms P hψ (by positivity) ((threshold_lt hC setting.card_le_mul).trans_le average)
  -- Put the parties of `U` back. Only they, the roots of the modulus and a few others fail to correlate.
  obtain ⟨ρ, entries⟩ := P.exists_relation hU linear
  have roots := (card_filter_eval_eq_zero_le P.modulus_ne_zero I).trans P.modulus_le
  refine ⟨ρ, le_trans (card_le_card fun z => ?_) (((card_union_le U _).trans
    (Nat.add_le_add size.le ((card_union_le _ _).trans (Nat.add_le_add roots weak)))).trans (by omega))⟩
  by_cases removed : z ∈ U
  · simp [removed]
  · simp only [mem_filter, mem_union, mem_sdiff, entries z removed]
    tauto

end ShamirLeakage
