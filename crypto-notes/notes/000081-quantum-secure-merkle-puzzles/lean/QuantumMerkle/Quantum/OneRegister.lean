import QuantumMerkle.Quantum.Commutators
import QuantumMerkle.Quantum.Means
import Shared.LinearAlgebra.Projections

/-! # A quantum query earns at most twice the root mean square (Section 5.3)

The register of one entry starts in the uniform superposition `φ`, and an attacker has to disturb that state to learn
anything. We inspect the register to see whether it has been disturbed and, if so, what value is in it. A score for the
outcomes gives an operator. Its drops may be large, but they form a diagonal matrix `Λ`, which commutes with a query. What
is left depends only on the vector `Λ φ`, whose length is the root mean square of the drops. -/

noncomputable section
namespace QuantumMerkle
open Matrix Shared.Quantum
open scoped ComplexOrder
variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- Compressing `Λ` to the complement of `φ` changes it by a multiple of the identity, up to an error of `‖Λ φ‖`. -/
theorem opNorm_sub_compression_le {Λ : Op Y} (hermitian : Λ.IsHermitian) {φ : Ket Y} (state : IsState φ) :
    (Λ - (1 - ketbra φ φ) * Λ * (1 - ketbra φ φ) - ((meanIn φ Λ / 2 : ℝ) : ℂ) • 1).opNorm ≤ ‖Λ *ᵥ φ‖₂ := by
  have split (x : Ket Y) : ∃ x', braket φ x' = 0 ∧ x = braket φ x • φ + x' :=
    ⟨x - braket φ x • φ, by simp [braket_sub_right, braket_smul_right, state.braket_self], by abel⟩
  have pythagoras (a : ℂ) {x' : Ket Y} (perp : braket φ x' = 0) : normSq (a • φ + x') = ‖a‖ ^ 2 + normSq x' := by
    simp [normSq_add, normSq_smul, braket_smul_left, perp, state.normSq_eq]
  obtain ⟨v', perp_v, hv⟩ := split (Λ *ᵥ φ)
  rw [← ofReal_meanIn φ hermitian] at hv
  generalize meanIn φ Λ = ν at hv
  refine (opNorm_le_iff_sq (norm₂_nonneg _)).2 fun x => ?_
  obtain ⟨x', perp_x, hx⟩ := split x
  generalize braket φ x = a at hx
  have cross : braket φ (Λ *ᵥ x') = braket v' x' := by
    rw [braket_mulVec_right, hermitian.eq, hv, braket_add_left, braket_smul_left, perp_x, mul_zero, zero_add]
  have image : (Λ - (1 - ketbra φ φ) * Λ * (1 - ketbra φ φ) - ((ν / 2 : ℝ) : ℂ) • 1) *ᵥ x =
      (braket v' x' + (ν / 2 : ℝ) * a) • φ + (a • v' - ((ν / 2 : ℝ) : ℂ) • x') := by
    have projected : (1 - ketbra φ φ) *ᵥ x = x' := by
      simp [sub_mulVec, ketbra_mulVec, hx, braket_add_right, braket_smul_right, state.braket_self, perp_x]
    rw [sub_mulVec, sub_mulVec, ← mulVec_mulVec, projected, ← mulVec_mulVec, sub_mulVec, ketbra_mulVec, cross, smul_mulVec,
      one_mulVec, one_mulVec, hx, mulVec_add, mulVec_smul, hv]
    ext y
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  -- The two mixed terms in the squared length of the image cancel.
  have length : ‖braket v' x' + (ν / 2 : ℝ) * a‖ ^ 2 + normSq (a • v' - ((ν / 2 : ℝ) : ℂ) • x') =
      ‖braket v' x'‖ ^ 2 + ‖a‖ ^ 2 * normSq v' + ν ^ 2 / 4 * (‖a‖ ^ 2 + normSq x') := by
    simp only [normSq_sub, normSq_smul, braket_smul_left, braket_smul_right, Complex.sq_norm, Complex.normSq_apply,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have cauchy : ‖braket v' x'‖ ^ 2 ≤ normSq v' * normSq x' := by
    simpa only [mul_pow, norm₂_sq] using pow_le_pow_left₀ (norm_nonneg _) (norm_braket_le v' x') 2
  have nonneg : 0 ≤ ν ^ 2 * (‖a‖ ^ 2 + normSq x') := mul_nonneg (sq_nonneg ν) (add_nonneg (sq_nonneg _) (normSq_nonneg _))
  simp only [norm₂_sq]
  rw [image, hv, hx, pythagoras _ perp_v, pythagoras _ perp_x,
    pythagoras _ (by simp only [braket_sub_right, braket_smul_right, perp_v, perp_x, mul_zero, sub_zero]), length,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  linarith

variable (Y) in
/-- The projector `Q` on the states that are orthogonal to the uniform superposition. -/
def disturbed : Op Y := 1 - ketbra (uniformKet Y) (uniformKet Y)

/-- The POVM that inspects a register. It finds it undisturbed (`A_⊥`), or disturbed and holding the value `σ` (`A_σ`). -/
def inspect : Option Y → Op Y
  | none => ketbra (uniformKet Y) (uniformKet Y)
  | some σ => ketbra (disturbed Y *ᵥ ket σ) (disturbed Y *ᵥ ket σ)

theorem inspect_some_apply_self (σ : Y) : inspect (some σ) σ σ = ((1 - (Fintype.card Y : ℝ)⁻¹) ^ 2 : ℝ) := by
  have diag : disturbed Y σ σ = (1 - (Fintype.card Y : ℝ)⁻¹ : ℝ) := by
    rw [disturbed, Matrix.sub_apply, one_apply_eq, ketbra_apply, Complex.star_def, Complex.mul_conj, ← Complex.sq_norm,
      norm_uniformKet_sq, Complex.ofReal_sub, Complex.ofReal_one]
  simp only [inspect, ketbra_apply, mulVec_ket, diag, Complex.star_def, Complex.conj_ofReal, sq, Complex.ofReal_mul]

theorem conjTranspose_disturbed : (disturbed Y)ᴴ = disturbed Y := by
  rw [disturbed, conjTranspose_sub, conjTranspose_one, conjTranspose_ketbra]

theorem sum_smul_inspect_some (f : Y → ℂ) : ∑ σ, f σ • inspect (some σ) = disturbed Y * diagonal f * disturbed Y := by
  have : diagonal f = ∑ σ, f σ • ketbra (ket σ) (ket σ) := by
    ext y y'
    by_cases h : y = y' <;> simp [Matrix.sum_apply, ketbra_apply, ket_apply, h]
  simp only [this, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, inspect, ← conj_ketbra,
    conjTranspose_disturbed]

variable [Nonempty Y]

theorem disturbed_mulVec_uniform : disturbed Y *ᵥ uniformKet Y = 0 := by
  rw [disturbed, sub_mulVec, one_mulVec, ketbra_mulVec, isState_uniformKet.braket_self, one_smul, sub_self]

theorem inspect_mulVec_uniform (o : Option Y) : inspect o *ᵥ uniformKet Y = if o = none then uniformKet Y else 0 := by
  cases o with
  | none => rw [inspect, ketbra_mulVec, isState_uniformKet.braket_self, one_smul, ite_eq_left rfl]
  | some σ =>
    rw [inspect, ketbra_mulVec, braket_mulVec_left, conjTranspose_disturbed, disturbed_mulVec_uniform, braket_zero_right,
      zero_smul, ite_eq_right (Option.some_ne_none σ)]

theorem isPOVM_inspect : IsPOVM (inspect (Y := Y)) where
  posSemidef o := by cases o <;> exact posSemidef_ketbra _
  sum_eq_one := by
    have projection : IsStarProjection (disturbed Y) := (isProjection_vecMulVec isState_uniformKet.braket_self).one_sub
    have := sum_smul_inspect_some fun _ : Y => 1
    simp only [one_smul, diagonal_one, Matrix.mul_one, projection.mul_self] at this
    rw [Fintype.sum_option, this, inspect, disturbed, add_sub_cancel]

/-- **The heart of Lemma 5.5(b).** If reading the entry lowers a score `w` by `r` in root mean square, then a query moves
the operator of `w` by at most `2 r`. -/
theorem movesAtMost_inspect (w : Option Y → ℝ) {r : ℝ} (nonneg : 0 ≤ r)
    (drop : ((unif Y).ex fun σ => (w none - w (some σ)) ^ 2) ≤ r ^ 2) :
    MovesAtMost id (∑ o, (w o : ℂ) • inspect o) (2 * r) := by
  intro phase bounded
  let Λ : Op Y := diagonal fun σ => (w none - w (some σ) : ℝ)
  have operator : ∑ o, (w o : ℂ) • inspect o = (w none : ℂ) • 1 - disturbed Y * Λ * disturbed Y := by
    rw [← sum_smul_inspect_some, ← isPOVM_inspect.sum_eq_one]
    simp only [Fintype.sum_option, smul_add, Finset.smul_sum, Complex.ofReal_sub, sub_smul, Finset.sum_sub_distrib]
    abel
  have commutes : ⁅∑ o, (w o : ℂ) • inspect o, diagonal phase⁆ = ⁅Λ - disturbed Y * Λ * disturbed Y, diagonal phase⁆ := by
    rw [operator]
    generalize disturbed Y * Λ * disturbed Y = B
    ext y y'
    by_cases h : y = y' <;> simp [lie_diagonal_apply, Λ, h]
  have hermitian : Λ.IsHermitian := isHermitian_diagonal_iff.2 fun _ => Complex.conj_ofReal _
  have short : ‖Λ *ᵥ uniformKet Y‖₂ ≤ r := by
    rw [ex_unif, div_eq_mul_inv, Finset.sum_mul] at drop
    simpa only [l2Norm_le_iff nonneg, Λ, mulVec_diagonal, norm_mul, mul_pow, norm_uniformKet_sq, Complex.norm_real,
      Real.norm_eq_abs, sq_abs] using drop
  exact (congrArg opNorm commutes).trans_le <| (opNorm_lie_diagonal_le_sub_smul _ _ bounded).trans <|
    mul_le_mul_of_nonneg_left ((opNorm_sub_compression_le hermitian isState_uniformKet).trans short) zero_le_two

end QuantumMerkle
