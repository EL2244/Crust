import Shared.Quantum.Entropy.DataProcessing

/-! # Mixtures

Relative entropy is jointly convex, and entropy and conditional entropy are concave. So separable states, and in particular
classical-quantum states, have nonnegative conditional entropy. -/

noncomputable section
namespace Shared.Quantum
open Matrix Finset
open scoped ComplexOrder Kronecker
variable {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype α] {p : α → ℝ}

/-! ## Relative entropy -/

theorem relativeEntropy_sum_le {ρ σ : α → Op ι} (hρ : ∀ a, (ρ a).PosSemidef) (hσ : ∀ a, (σ a).PosSemidef)
    (h : ∀ a, SupportedOn (ρ a) (σ a)) : relativeEntropy (∑ a, ρ a) (∑ a, σ a) ≤ ∑ a, relativeEntropy (ρ a) (σ a) := by
  classical
  rw [← relativeEntropy_controlled (fun a => (hρ a).1) fun a => (hσ a).1, ← traceLeft_controlled, ← traceLeft_controlled]
  refine isChannel_traceLeft.relativeEntropy_le (posSemidef_controlled hρ) (posSemidef_controlled hσ) fun v hv => funext fun q => ?_
  rw [controlled_mulVec]
  exact congrFun (h q.1 _ (funext fun i => (controlled_mulVec σ v (q.1, i)).symm.trans (congrFun hv _))) q.2

theorem relativeEntropy_smul_right {ρ σ : Op ι} (hσ : σ.IsHermitian) (h : SupportedOn ρ σ) {c : ℝ}
    (hc : c ≠ 0) : relativeEntropy ρ (c • σ) = relativeEntropy ρ σ - Real.logb 2 c * ρ.trace.re := by
  have d := hσ.isDiagonalization
  have logs := h.mul_eq_mul ((d.mul ((d.smul c).cfc (Real.logb 2))).unique
    (d.mul ((isDiagonalization_smul_one d.1 (Real.logb 2 c)).add (d.cfc (Real.logb 2)))) fun i => by
      by_cases e : hσ.eigenvalues i = 0
      · simp [e]
      · rw [Real.logb_mul hc e])
  rw [relativeEntropy_eq, relativeEntropy_eq, logs]
  simp [Matrix.mul_add]; ring

theorem relativeEntropy_smul {ρ σ : Op ι} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (h : SupportedOn ρ σ) (c : ℝ) :
    relativeEntropy (c • ρ) (c • σ) = c * relativeEntropy ρ σ := by
  by_cases hc : c = 0
  · simp [hc, relativeEntropy]
  have := relativeEntropy_smul_right hσ h hc
  rw [relativeEntropy_eq] at this
  rw [relativeEntropy_eq, vonNeumannEntropy_smul hρ, Matrix.smul_mul, trace_smul, Complex.smul_re, smul_eq_mul]
  linear_combination c * this

/-- The joint convexity of relative entropy. -/
theorem relativeEntropy_convex {ρ σ : α → Op ι} (hp : ∀ a, 0 ≤ p a) (hρ : ∀ a, (ρ a).PosSemidef) (hσ : ∀ a, (σ a).PosSemidef)
    (h : ∀ a, SupportedOn (ρ a) (σ a)) :
    relativeEntropy (∑ a, p a • ρ a) (∑ a, p a • σ a) ≤ ∑ a, p a * relativeEntropy (ρ a) (σ a) := by
  refine (relativeEntropy_sum_le (fun a => (hρ a).smul (hp a)) (fun a => (hσ a).smul (hp a)) fun a v => ?_).trans_eq
    (sum_congr rfl fun a _ => relativeEntropy_smul (hρ a).1 (hσ a).1 (h a) _)
  simp only [smul_mulVec, smul_eq_zero]
  exact Or.imp_right (h a v)

/-! ## Entropy and conditional entropy -/

theorem conditionalEntropy_smul {ρ : Op (ι × κ)} (h : ρ.IsHermitian) (c : ℝ) :
    conditionalEntropy (c • ρ) = c * conditionalEntropy ρ := by
  simp only [conditionalEntropy, traceLeft_smul, vonNeumannEntropy_smul h, vonNeumannEntropy_smul (isHermitian_traceLeft h),
    trace_traceLeft]
  ring

theorem sum_conditionalEntropy_le {ρ : α → Op (ι × κ)} (h : ∀ a, (ρ a).PosSemidef) :
    ∑ a, conditionalEntropy (ρ a) ≤ conditionalEntropy (∑ a, ρ a) := by
  have e : (1 : Op ι) ⊗ₖ traceLeft (∑ a, ρ a) = ∑ a, (1 : Op ι) ⊗ₖ traceLeft (ρ a) := by
    ext; simp only [traceLeft_sum, Matrix.sum_apply, kroneckerMap_apply, mul_sum]
  rw [conditionalEntropy_eq_neg_relativeEntropy (posSemidef_sum _ fun a _ => h a).1, e,
    sum_congr rfl fun a _ => conditionalEntropy_eq_neg_relativeEntropy (h a).1, sum_neg_distrib, neg_le_neg_iff]
  exact relativeEntropy_sum_le h (fun a => PosSemidef.kronecker .one (posSemidef_traceLeft (h a)))
    fun a => supportedOn_one_kronecker (h a)

/-- The concavity of conditional entropy. -/
theorem conditionalEntropy_concave {ρ : α → Op (ι × κ)} (hp : ∀ a, 0 ≤ p a) (h : ∀ a, (ρ a).PosSemidef) :
    ∑ a, p a * conditionalEntropy (ρ a) ≤ conditionalEntropy (∑ a, p a • ρ a) :=
  (sum_congr rfl fun a _ => conditionalEntropy_smul (h a).1 (p a)).ge.trans (sum_conditionalEntropy_le fun a => (h a).smul (hp a))

/-- The mutual information of a classical-quantum state is Holevo's χ. -/
theorem mutualInformation_controlled_smul [DecidableEq α] (p : α → ℝ) {ρ : α → Op ι} (h : ∀ a, IsDensity (ρ a)) :
    mutualInformation (controlled fun a => p a • ρ a) =
      vonNeumannEntropy (∑ a, p a • ρ a) - ∑ a, p a * vonNeumannEntropy (ρ a) := by
  have e : (fun a => (p a • ρ a).trace) = fun a => (p a : ℂ) := funext fun a => by simp [(h a).trace_eq_one]
  rw [mutualInformation, traceRight_controlled, traceLeft_controlled, vonNeumannEntropy_controlled_smul p h, e,
    vonNeumannEntropy_diagonal]
  ring

theorem isDensity_controlled_smul [DecidableEq α] {ρ : α → Op ι} (hp : ∀ a, 0 ≤ p a) (total : ∑ a, p a = 1)
    (h : ∀ a, IsDensity (ρ a)) : IsDensity (controlled fun a => p a • ρ a) :=
  isDensity_controlled (fun a => (h a).posSemidef.smul (hp a))
    ((trace_sum _ _).symm.trans (isDensity_sum (fun a _ => hp a) total fun a _ => h a).trace_eq_one)

/-- The concavity of entropy. -/
theorem vonNeumannEntropy_concave {ρ : α → Op ι} (hp : ∀ a, 0 ≤ p a) (total : ∑ a, p a = 1) (h : ∀ a, IsDensity (ρ a)) :
    ∑ a, p a * vonNeumannEntropy (ρ a) ≤ vonNeumannEntropy (∑ a, p a • ρ a) := by
  classical
  rw [← sub_nonneg, ← mutualInformation_controlled_smul p h]
  exact mutualInformation_nonneg (isDensity_controlled_smul hp total h)

/-! ## Separable states -/

section Separable
variable {σ : α → Op ι} {τ : α → Op κ} (hp : ∀ a, 0 ≤ p a) (hσ : ∀ a, IsDensity (σ a)) (hτ : ∀ a, IsDensity (τ a))
include hp hσ hτ

theorem conditionalEntropy_separable_nonneg : 0 ≤ conditionalEntropy (∑ a, p a • σ a ⊗ₖ τ a) := by
  refine (sum_nonneg fun a _ => mul_nonneg (hp a) ?_).trans
    (conditionalEntropy_concave hp fun a => ((hσ a).kronecker (hτ a)).posSemidef)
  rw [conditionalEntropy_kronecker (hσ a) (hτ a)]
  exact vonNeumannEntropy_nonneg (hσ a)

theorem mutualInformation_separable_le_left (total : ∑ a, p a = 1) :
    mutualInformation (∑ a, p a • σ a ⊗ₖ τ a) ≤ Real.logb 2 (Fintype.card ι) := by
  rw [mutualInformation_eq_sub]
  exact (sub_le_self _ (conditionalEntropy_separable_nonneg hp hσ hτ)).trans
    (vonNeumannEntropy_le_logb_card (isDensity_sum (fun a _ => hp a) total fun a _ => (hσ a).kronecker (hτ a)).traceRight)

theorem mutualInformation_separable_le_right (total : ∑ a, p a = 1) :
    mutualInformation (∑ a, p a • σ a ⊗ₖ τ a) ≤ Real.logb 2 (Fintype.card κ) := by
  have e : (∑ a, p a • σ a ⊗ₖ τ a).submatrix Prod.swap Prod.swap = ∑ a, p a • τ a ⊗ₖ σ a := by
    ext; simp [Matrix.sum_apply, mul_comm]
  rw [← mutualInformation_swap (isDensity_sum (fun a _ => hp a) total fun a _ => (hσ a).kronecker (hτ a)).isHermitian, e]
  exact mutualInformation_separable_le_left hp hτ hσ total

end Separable

/-! ## Classical-quantum states -/

/-- The entropy of a mixture exceeds the mean entropy of its parts by at most the entropy of the weights. -/
theorem vonNeumannEntropy_mixture_le {ρ : α → Op ι} (hp : ∀ a, 0 ≤ p a) (h : ∀ a, IsDensity (ρ a)) :
    vonNeumannEntropy (∑ a, p a • ρ a) ≤ -∑ a, p a * Real.logb 2 (p a) + ∑ a, p a * vonNeumannEntropy (ρ a) := by
  classical
  have e : ∑ a, p a • ketbra (ket a) (ket a) ⊗ₖ ρ a = controlled fun a => p a • ρ a := by
    ext ⟨a, i⟩ ⟨b, j⟩
    by_cases e : a = b <;> simp [Matrix.sum_apply, controlled_apply, ketbra_apply, ket_apply, e]
  have := conditionalEntropy_separable_nonneg hp (fun a => (isState_ket a).isDensity) h
  rwa [e, conditionalEntropy, sub_nonneg, traceLeft_controlled, vonNeumannEntropy_controlled_smul p h] at this

/-- A positive semidefinite operator is its trace times a state. -/
theorem exists_eq_trace_smul [Nonempty ι] {ρ : Op ι} (h : ρ.PosSemidef) : ∃ σ, IsDensity σ ∧ ρ.trace.re • σ = ρ := by
  by_cases h0 : ρ.trace.re = 0
  · exact ⟨_, isDensity_maximallyMixed, by rw [h0, zero_smul, eq_zero_of_re_trace h h0]⟩
  · exact ⟨_, isDensity_normalize h h0, smul_inv_smul₀ h0 ρ⟩

/-- In a classical-quantum state, the quantum part has at most the entropy of the whole. -/
theorem vonNeumannEntropy_sum_le {ρ : α → Op ι} (h : ∀ a, (ρ a).PosSemidef) :
    vonNeumannEntropy (∑ a, ρ a) ≤ ∑ a, vonNeumannEntropy (ρ a) := by
  classical
  rcases isEmpty_or_nonempty ι with _ | _
  · simp [vonNeumannEntropy]
  choose σ hσ e using fun a => exists_eq_trace_smul (h a)
  have := vonNeumannEntropy_mixture_le (fun a => re_trace_nonneg (h a)) hσ
  rw [← vonNeumannEntropy_controlled_smul _ hσ] at this
  simpa only [e, vonNeumannEntropy_controlled fun a => (h a).1] using this

/-- Summed over the blocks of a classical-quantum state, this says that the classical part has at most the entropy of the whole. -/
theorem neg_trace_mul_logb_le {ρ : Op ι} (h : ρ.PosSemidef) : -(ρ.trace.re * Real.logb 2 ρ.trace.re) ≤ vonNeumannEntropy ρ := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp [vonNeumannEntropy]
  obtain ⟨σ, hσ, e⟩ := exists_eq_trace_smul h
  have := vonNeumannEntropy_smul hσ.isHermitian ρ.trace.re
  rw [e, hσ.re_trace] at this
  linarith [mul_nonneg (re_trace_nonneg h) (vonNeumannEntropy_nonneg hσ)]

end Shared.Quantum
