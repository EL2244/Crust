import MatchingSDP.Lifting.Alternation
import MatchingSDP.Lifting.FourierNorm

/-!
# Applying the pseudo-expectation (Section 5.6, Step 4)

Node `u` sees the variables `var u 0, …, var u (d - 1)`. As a function of the variables, the weight of `σ` has degree at
most `d |σ|` and carries the factor `Λ^(-|σ|)`, where `|σ|` counts the nodes with `σ u ≠ 0`. So the terms of a psd
quadratic form in the weights fall into two groups: those of low degree, which make up a sum of squares, and the others,
which are tiny. -/

noncomputable section

namespace MatchingSDP

open Finset Cube

variable {V E T : Type} [Fintype V] [Fintype E] [Fintype T] {pE : ((E → Bool) → ℝ) →ₗ[ℝ] ℝ} {d k : ℕ} {Λ : ℝ}

omit [Fintype E] in
theorem apply_quadraticForm (H : Matrix T T ℝ) (q : T → (E → Bool) → ℝ) :
    (pE fun z => ∑ t, ∑ t', q t z * H t t' * q t' z) = ∑ t, ∑ t', H t t' * pE (q t * q t') := by
  have : (fun z => ∑ t, ∑ t', q t z * H t t' * q t' z) = ∑ t, ∑ t', H t t' • (q t * q t') :=
    funext fun z => by simp [mul_assoc, mul_left_comm]
  simp only [this, map_sum, map_smul, smul_eq_mul]

/-- A psd quadratic form in functions of degree at most `k` is a sum of squares of such functions. -/
theorem IsPseudoExpectation.quadraticForm_nonneg (h : IsPseudoExpectation pE k) {H : Matrix T T ℝ} (psd : H.PosSemidef)
    {q : T → (E → Bool) → ℝ} (low : ∀ t, DegreeLE (q t) k) : 0 ≤ pE fun z => ∑ t, ∑ t', q t z * H t t' * q t' z := by
  obtain ⟨X, rfl⟩ := psd.exists_eq_conjTranspose_mul_self
  have : (fun z => ∑ t, ∑ t', q t z * (X.conjTranspose * X) t t' * q t' z) =
      ∑ i, (fun z => ∑ t, X i t * q t z) ^ 2 := by
    funext z
    simp only [Finset.sum_apply, Pi.pow_apply]
    simp only [sq, sum_mul_sum]
    rw [sum_comm_cycle, sum_comm_cycle]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, mul_sum, sum_mul]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [this, map_sum]
  exact sum_nonneg fun i _ => h.sq_nonneg _ (.sum fun t _ => (low t).const_mul _)

/-- The paper's `|σ|`: the number of nodes that a term involves. -/
def nodesIn (σ : V → Bits d) : ℕ := #{u | σ u ≠ ⊥}

/-- The weight of `σ` as a function of the variables. It is the paper's `Λ^(-|σ|) 1_σ(z)`. -/
def term (Λ : ℝ) (var : V → Fin d → E) (σ : V → Bits d) (z : E → Bool) : ℝ := weights Λ (fun u => z ∘ var u) σ

theorem degreeLE_term (var : V → Fin d → E) (σ : V → Bits d) : DegreeLE (term Λ var σ) (d * nodesIn σ) := by
  classical
  have factor (u : V) : DegreeLE (fun z => weight Λ (z ∘ var u) (σ u)) (if σ u ≠ ⊥ then d else 0) := by
    by_cases h : σ u = ⊥
    · simpa [weight, h] using degreeLE_const 1 0
    · refine degreeLE_of_dependsOn (J := univ.image (var u)) (fun z z' same => ?_) (card_image_le.trans (by simp [h]))
      rw [show z ∘ var u = z' ∘ var u from funext fun i => same _ (by simp)]
  refine (DegreeLE.prod fun u _ => factor u).mono ?_
  rw [← sum_filter, sum_const, smul_eq_mul, mul_comm, nodesIn]

theorem fourierNorm_term_le (hΛ : 0 ≤ Λ) (var : V → Fin d → E) (σ : V → Bits d) :
    fourierNorm (term Λ var σ) ≤ Λ⁻¹ ^ nodesIn σ := by
  rw [nodesIn, ← prod_const, prod_filter]
  refine fourierNorm_prod_le univ fun u => ?_
  by_cases h : σ u = ⊥
  · simp [weight, h, fourierNorm_const]
  · have := (fourierNorm_mul_le (fun _ => Λ⁻¹) _).trans
      (mul_le_of_le_one_right (fourierNorm_nonneg _) (fourierNorm_subcube_le (var u) (σ u)))
    simpa [weight, h, fourierNorm_const, abs_of_nonneg hΛ] using this

/-- **Only the terms of high degree can be negative**, and each of them has a factor `Λ^(-(k+1))` or less. -/
theorem IsPseudoExpectation.almost_nonneg [DecidableEq V] (h : IsPseudoExpectation pE (d * k))
    (bounded : ∀ S, |pE (chi S)| ≤ 1) (hΛ : 1 ≤ Λ) (var : V → Fin d → E) {H : Matrix (V → Bits d) (V → Bits d) ℝ}
    (psd : H.PosSemidef) {M : ℝ} (entries : ∀ σ σ', |H σ σ'| ≤ M) :
    -((4 ^ d) ^ Fintype.card V * (M / Λ ^ (k + 1))) ≤
      pE fun z => ∑ σ, ∑ σ', term Λ var σ z * H σ σ' * term Λ var σ' z := by
  have Λ₀ : 0 < Λ := one_pos.trans_le hΛ
  have M₀ : 0 ≤ M := (abs_nonneg _).trans (entries ⊥ ⊥)
  let low (σ) := if nodesIn σ ≤ k then term Λ var σ else 0
  have squares := h.quadraticForm_nonneg psd (q := low) fun σ => by
    by_cases hσ : nodesIn σ ≤ k <;> simp only [low, hσ, ite_true, ite_false]
    exacts [(degreeLE_term var σ).mono (Nat.mul_le_mul_left d hσ), degreeLE_const 0 _]
  have high (σ σ') (many : k + 1 ≤ nodesIn σ + nodesIn σ') : |pE (term Λ var σ * term Λ var σ')| ≤ Λ⁻¹ ^ (k + 1) :=
    calc _ ≤ fourierNorm (term Λ var σ) * fourierNorm (term Λ var σ') :=
          (abs_le_fourierNorm bounded _).trans (fourierNorm_mul_le ..)
      _ ≤ Λ⁻¹ ^ nodesIn σ * Λ⁻¹ ^ nodesIn σ' :=
          mul_le_mul (fourierNorm_term_le Λ₀.le ..) (fourierNorm_term_le Λ₀.le ..)
            (fourierNorm_nonneg _) (by positivity)
      _ ≤ _ := (pow_add ..).ge.trans (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hΛ) many)
  have each (σ σ') : H σ σ' * pE (low σ * low σ') - M / Λ ^ (k + 1) ≤ H σ σ' * pE (term Λ var σ * term Λ var σ') := by
    by_cases both : nodesIn σ ≤ k ∧ nodesIn σ' ≤ k
    · simp only [low, both, ite_true]
      exact sub_le_self _ (by positivity)
    · have : low σ * low σ' = 0 := by
        rcases not_and_or.1 both with h | h <;> simp only [low, ite_eq_right h, zero_mul, mul_zero]
      rw [this, map_zero, mul_zero, zero_sub, div_eq_mul_inv, ← inv_pow]
      exact neg_le_of_abs_le
        ((abs_mul ..).trans_le (mul_le_mul (entries σ σ') (high σ σ' (by omega)) (abs_nonneg _) M₀))
  have count : ((4 : ℝ) ^ d) ^ Fintype.card V = Fintype.card (V → Bits d) * Fintype.card (V → Bits d) := by
    norm_num [← mul_pow]
  rw [apply_quadraticForm] at squares ⊢
  refine le_trans ?_ (sum_le_sum fun σ _ => sum_le_sum fun σ' _ => each σ σ')
  simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, count]
  linarith

end MatchingSDP
