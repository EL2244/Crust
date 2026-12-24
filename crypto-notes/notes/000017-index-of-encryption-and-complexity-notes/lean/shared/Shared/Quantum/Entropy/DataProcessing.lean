import Shared.Quantum.Entropy.Basic
import Shared.Quantum.Entropy.Monotonicity
import Shared.Quantum.Mixed.Channels

/-! # Subadditivity, strong subadditivity and data processing

Conditional entropy and mutual information are relative entropies, so these inequalities are cases of Klein's inequality and of
the monotonicity of relative entropy. -/

noncomputable section
namespace Shared.Quantum
open Matrix Finset
open scoped ComplexOrder Kronecker
variable {ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
attribute [local irreducible] vonNeumannEntropy

/-! ## Supports -/

section Supports
variable {ρ σ : Op ι}

omit [DecidableEq ι] in
theorem SupportedOn.mul_eq_mul (h : SupportedOn ρ σ) {M N : Op ι} (e : σ * M = σ * N) : ρ * M = ρ * N := by
  rw [← sub_eq_zero, ← Matrix.mul_sub] at e ⊢
  ext i j
  exact congrFun (h (fun k => (M - N) k j) (funext fun k => congrFun (congrFun e k) j)) i

omit [DecidableEq ι] in
theorem supportedOn_of_mul_eq {X : Op ι} (h : X * σ = ρ) : SupportedOn ρ σ := fun v hv => by
  rw [← h, ← mulVec_mulVec, hv, mulVec_zero]

theorem supportedOn_one (ρ : Op ι) : SupportedOn ρ 1 := supportedOn_of_mul_eq (Matrix.mul_one ρ)

/-- If 0 ≤ ρ ≤ c σ, then the support of `ρ` lies in that of `σ`. -/
theorem supportedOn_of_le (hρ : ρ.PosSemidef) {c : ℝ} (h : (c • σ - ρ).PosSemidef) : SupportedOn ρ σ := fun v hv => by
  have := h.dotProduct_mulVec_nonneg v
  rw [sub_mulVec, smul_mulVec, hv, smul_zero, zero_sub, dotProduct_neg, neg_nonneg] at this
  exact hρ.dotProduct_mulVec_zero_iff.1 (le_antisymm this (hρ.dotProduct_mulVec_nonneg v))

/-- `σ⁻¹ σ`, with the inverse taken on the support, is the projector on the support. -/
theorem SupportedOn.mul_inv_mul (h : SupportedOn ρ σ) (hσ : σ.IsHermitian) : ρ * (cfc (fun x : ℝ => x⁻¹) σ * σ) = ρ := by
  refine (h.mul_eq_mul ?_).trans (Matrix.mul_one ρ)
  rw [hσ.cfc_mul_self, hσ.self_mul_cfc, Matrix.mul_one]
  exact (_root_.cfc_congr fun x _ => by by_cases e : x = 0 <;> simp [e]).trans hσ.cfc_id

end Supports

variable {ρ : Op (ι × κ)}

theorem supportedOn_one_kronecker (h : ρ.PosSemidef) : SupportedOn ρ ((1 : Op ι) ⊗ₖ traceLeft ρ) := fun v hv => by
  have piece (i : ι) {u : Ket κ} (hu : traceLeft ρ *ᵥ u = 0) : ρ *ᵥ tensor (ket i) u = 0 := by
    have zero := congrArg (star u ⬝ᵥ ·) hu
    simp only [traceLeft_eq_sum_branch, sum_mulVec, dotProduct_sum, dotProduct_zero] at zero
    rw [sum_eq_zero_iff_of_nonneg fun j _ => (posSemidef_branch h j).dotProduct_mulVec_nonneg u] at zero
    rw [← h.dotProduct_mulVec_zero_iff, ← zero i (mem_univ i)]
    simp [mulVec, dotProduct, Fintype.sum_prod_type_right, ket_apply, branch_apply, apply_ite (starRingEnd ℂ)]
  have split : v = ∑ i, tensor (ket i) fun k => v (i, k) := by ext; simp [Finset.sum_apply, ket_apply]
  rw [split, mulVec_sum]
  exact sum_eq_zero fun i _ => piece i (funext fun k => (one_kronecker_mulVec _ v (i, k)).symm.trans (congrFun hv _))

theorem supportedOn_kronecker_one (h : ρ.PosSemidef) : SupportedOn ρ (traceRight ρ ⊗ₖ (1 : Op κ)) := by
  have h' := h.submatrix (Prod.swap : κ × ι → ι × κ)
  have e : traceRight ρ ⊗ₖ (1 : Op κ) = ((1 : Op κ) ⊗ₖ traceRight ρ).submatrix Prod.swap Prod.swap := by
    ext; exact mul_comm _ _
  rw [e]
  exact (isChannel_submatrix (Equiv.prodComm ι κ)).supportedOn (PosSemidef.kronecker .one (posSemidef_traceLeft h'))
    (supportedOn_one_kronecker h')

/-- A state is supported on the product of its marginals. -/
theorem supportedOn_kronecker (h : ρ.PosSemidef) : SupportedOn ρ (traceRight ρ ⊗ₖ traceLeft ρ) := by
  have hA := posSemidef_traceRight h
  have hB := posSemidef_traceLeft h
  have eA := (supportedOn_kronecker_one h).mul_inv_mul (PosSemidef.kronecker hA .one).1
  have eB := (supportedOn_one_kronecker h).mul_inv_mul (PosSemidef.kronecker .one hB).1
  refine supportedOn_of_mul_eq (X := ρ * cfc (fun x : ℝ => x⁻¹) (traceRight ρ) ⊗ₖ cfc (fun x : ℝ => x⁻¹) (traceLeft ρ))
    (Eq.trans ?_ ((congrArg (· * _) eA).trans eB))
  simp only [hA.1.cfc_kronecker_one, hB.1.cfc_one_kronecker, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one,
    Matrix.one_mul]

/-! ## As relative entropies -/

theorem conditionalEntropy_eq_neg_relativeEntropy (h : ρ.IsHermitian) :
    conditionalEntropy ρ = -relativeEntropy ρ ((1 : Op ι) ⊗ₖ traceLeft ρ) := by
  have hB := isHermitian_traceLeft h
  rw [relativeEntropy_eq, hB.cfc_one_kronecker, trace_mul_comm, ← trace_mul_traceLeft, trace_mul_comm, conditionalEntropy,
    vonNeumannEntropy.eq_1 (traceLeft ρ)]
  ring

/-- The relative entropy with respect to a product. -/
theorem relativeEntropy_kronecker_right {σ : Op ι} {τ : Op κ} (hσ : σ.IsHermitian) (hτ : τ.IsHermitian)
    (h : SupportedOn ρ (σ ⊗ₖ τ)) : relativeEntropy ρ (σ ⊗ₖ τ) =
      mutualInformation ρ + relativeEntropy (traceRight ρ) σ + relativeEntropy (traceLeft ρ) τ := by
  have d := hσ.isDiagonalization.kronecker hτ.isDiagonalization
  have dA := (hσ.isDiagonalization_cfc (Real.logb 2)).kronecker (isDiagonalization_one hτ.eigenvectors_mem_unitaryGroup)
  have dB := (isDiagonalization_one hσ.eigenvectors_mem_unitaryGroup).kronecker (hτ.isDiagonalization_cfc (Real.logb 2))
  -- On the support, the logarithm of a product is the sum of the logarithms.
  have logs := h.mul_eq_mul ((d.mul (d.cfc (Real.logb 2))).unique (d.mul (dA.add dB)) fun p => by rw [mul_mul_logb_mul]; ring)
  rw [relativeEntropy_eq, relativeEntropy_eq, relativeEntropy_eq, logs,
    trace_mul_comm ρ, Matrix.add_mul, trace_add, ← trace_mul_traceLeft, ← trace_mul_traceRight, Complex.add_re,
    trace_mul_comm (traceRight ρ), trace_mul_comm (traceLeft ρ), mutualInformation]
  ring

theorem mutualInformation_eq_relativeEntropy (h : ρ.PosSemidef) :
    mutualInformation ρ = relativeEntropy ρ (traceRight ρ ⊗ₖ traceLeft ρ) := by
  simp [relativeEntropy_kronecker_right (isHermitian_traceRight h.1) (isHermitian_traceLeft h.1) (supportedOn_kronecker h)]

/-! ## Identities -/

theorem mutualInformation_eq_sub (ρ : Op (ι × κ)) :
    mutualInformation ρ = vonNeumannEntropy (traceRight ρ) - conditionalEntropy ρ := by
  rw [mutualInformation, conditionalEntropy]; ring

theorem mutualInformation_swap (h : ρ.IsHermitian) : mutualInformation (ρ.submatrix Prod.swap Prod.swap) = mutualInformation ρ :=
  congrArg₂ (· - ·) (add_comm _ _) (vonNeumannEntropy_submatrix h (Equiv.prodComm κ ι))

theorem conditionalEntropy_kronecker {σ : Op ι} {τ : Op κ} (hσ : IsDensity σ) (hτ : IsDensity τ) :
    conditionalEntropy (σ ⊗ₖ τ) = vonNeumannEntropy σ := by
  rw [conditionalEntropy, vonNeumannEntropy_kronecker hσ hτ, hσ.traceLeft_kronecker, add_sub_cancel_right]

theorem mutualInformation_kronecker {σ : Op ι} {τ : Op κ} (hσ : IsDensity σ) (hτ : IsDensity τ) :
    mutualInformation (σ ⊗ₖ τ) = 0 := by
  rw [mutualInformation_eq_sub, conditionalEntropy_kronecker hσ hτ, hτ.traceRight_kronecker, sub_self]

/-- The chain rule I(A;BC) = I(A;C) + I(A;B|C). -/
theorem mutualInformation_chain (ρ : Op (ι × κ × μ)) :
    mutualInformation ρ = mutualInformation (onRight traceLeft ρ) + conditionalMutualInformation ρ := by
  simp only [mutualInformation_eq_sub, conditionalMutualInformation, isChannel_traceLeft.traceRight_onRight]; ring

/-! ## Inequalities -/

theorem mutualInformation_nonneg (h : IsDensity ρ) : 0 ≤ mutualInformation ρ := by
  rw [mutualInformation_eq_relativeEntropy h.posSemidef]
  exact relativeEntropy_nonneg h (h.traceRight.kronecker h.traceLeft) (supportedOn_kronecker h.posSemidef)

/-- Subadditivity. -/
theorem vonNeumannEntropy_le_add (h : IsDensity ρ) :
    vonNeumannEntropy ρ ≤ vonNeumannEntropy (traceRight ρ) + vonNeumannEntropy (traceLeft ρ) :=
  sub_nonneg.1 (mutualInformation_nonneg h)

/-- A channel on B does not decrease S(A|B). -/
theorem IsChannel.conditionalEntropy_le_onRight {Φ : Op κ → Op μ} (hΦ : IsChannel Φ) (h : ρ.PosSemidef) :
    conditionalEntropy ρ ≤ conditionalEntropy (Quantum.onRight Φ ρ) := by
  rw [conditionalEntropy_eq_neg_relativeEntropy h.1, conditionalEntropy_eq_neg_relativeEntropy (hΦ.hasKraus.onRight.posSemidef h).1,
    hΦ.hasKraus.traceLeft_onRight, ← hΦ.hasKraus.onRight_kronecker, neg_le_neg_iff]
  exact hΦ.onRight.relativeEntropy_le h (PosSemidef.kronecker .one (posSemidef_traceLeft h)) (supportedOn_one_kronecker h)

/-- A channel on B does not increase I(A;B). -/
theorem IsChannel.mutualInformation_onRight_le {Φ : Op κ → Op μ} (hΦ : IsChannel Φ) (h : ρ.PosSemidef) :
    mutualInformation (Quantum.onRight Φ ρ) ≤ mutualInformation ρ := by
  rw [mutualInformation_eq_sub, mutualInformation_eq_sub, hΦ.traceRight_onRight]
  exact sub_le_sub_left (hΦ.conditionalEntropy_le_onRight h) _

/-- A channel on A does not increase I(A;B). -/
theorem IsChannel.mutualInformation_onLeft_le {Φ : Op ι → Op μ} (hΦ : IsChannel Φ) (h : ρ.PosSemidef) :
    mutualInformation (Quantum.onLeft Φ ρ) ≤ mutualInformation ρ := by
  rw [← mutualInformation_swap h.1, ← mutualInformation_swap (hΦ.hasKraus.onLeft.posSemidef h).1,
    show (Quantum.onLeft Φ ρ).submatrix Prod.swap Prod.swap = Quantum.onRight Φ (ρ.submatrix Prod.swap Prod.swap) from rfl]
  exact hΦ.mutualInformation_onRight_le (ρ := ρ.submatrix Prod.swap Prod.swap) (h.submatrix Prod.swap)

/-- Strong subadditivity (Lieb and Ruskai). -/
theorem conditionalMutualInformation_nonneg {ρ : Op (ι × κ × μ)} (h : ρ.PosSemidef) : 0 ≤ conditionalMutualInformation ρ :=
  sub_nonneg.2 (isChannel_traceLeft.conditionalEntropy_le_onRight h)

/-- A unital channel does not decrease the entropy. -/
theorem IsChannel.vonNeumannEntropy_le {Φ : Op ι → Op κ} (hΦ : IsChannel Φ) (unital : Φ 1 = 1) {ρ : Op ι} (h : ρ.PosSemidef) :
    vonNeumannEntropy ρ ≤ vonNeumannEntropy (Φ ρ) := by
  have := hΦ.relativeEntropy_le h .one (supportedOn_one ρ)
  rwa [unital, relativeEntropy_one, relativeEntropy_one, neg_le_neg_iff] at this

end Shared.Quantum
