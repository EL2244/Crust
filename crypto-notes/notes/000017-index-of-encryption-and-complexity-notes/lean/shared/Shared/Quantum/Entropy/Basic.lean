import Shared.Quantum.Definitions.Information
import Shared.Quantum.Mixed.PartialTrace
import Shared.Quantum.Entropy.Weights
import Shared.LinearAlgebra.MatrixFunctions
import Shared.LinearAlgebra.Logb

/-! # Computing the von Neumann entropy

Its invariances, its values on products and on block-diagonal operators, and its range. Where a statement does not need the
trace to be one, it is made for all Hermitian or all positive semidefinite operators. -/

noncomputable section
namespace Shared.Quantum
open Matrix Finset
open scoped ComplexOrder Kronecker
variable {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype α] [DecidableEq α] {ρ : Op ι}

/-! ## Formulas and invariances -/

theorem vonNeumannEntropy_eq_sum {U : Op ι} {d : ι → ℝ} (h : ρ.IsDiagonalization U d) :
    vonNeumannEntropy ρ = -∑ i, d i * Real.logb 2 (d i) := congrArg Neg.neg (h.mul (h.cfc (Real.logb 2))).re_trace_eq

/-- The von Neumann entropy is the Shannon entropy of the eigenvalues. -/
theorem vonNeumannEntropy_eq_sum_eigenvalues (h : ρ.IsHermitian) :
    vonNeumannEntropy ρ = -∑ i, h.eigenvalues i * Real.logb 2 (h.eigenvalues i) := vonNeumannEntropy_eq_sum h.isDiagonalization

theorem relativeEntropy_eq (ρ σ : Op ι) : relativeEntropy ρ σ = -vonNeumannEntropy ρ - (ρ * cfc (Real.logb 2) σ).trace.re := by
  rw [relativeEntropy, vonNeumannEntropy, mul_sub, trace_sub, Complex.sub_re, neg_neg]

@[simp] theorem relativeEntropy_self (ρ : Op ι) : relativeEntropy ρ ρ = 0 := by simp [relativeEntropy]

theorem relativeEntropy_smul_one (ρ : Op ι) (c : ℝ) :
    relativeEntropy ρ (c • 1) = -vonNeumannEntropy ρ - Real.logb 2 c * ρ.trace.re := by
  rw [relativeEntropy_eq, cfc_smul_one]; simp

theorem relativeEntropy_one (ρ : Op ι) : relativeEntropy ρ 1 = -vonNeumannEntropy ρ := by
  simpa using relativeEntropy_smul_one ρ 1

/-- The entropy of a diagonal state is the Shannon entropy of its diagonal. -/
theorem vonNeumannEntropy_diagonal (p : ι → ℝ) :
    vonNeumannEntropy (diagonal fun i => (p i : ℂ)) = -∑ i, p i * Real.logb 2 (p i) :=
  vonNeumannEntropy_eq_sum (isDiagonalization_diagonal (𝕜 := ℂ) p)

theorem relativeEntropy_diagonal (p q : ι → ℝ) : relativeEntropy (diagonal fun i => (p i : ℂ)) (diagonal fun i => (q i : ℂ)) =
    ∑ i, p i * (Real.logb 2 (p i) - Real.logb 2 (q i)) :=
  have hp := isDiagonalization_diagonal (𝕜 := ℂ) p
  (hp.mul ((hp.cfc (Real.logb 2)).sub ((isDiagonalization_diagonal q).cfc (Real.logb 2)))).re_trace_eq

@[simp] theorem vonNeumannEntropy_zero : vonNeumannEntropy (0 : Op ι) = 0 := by simp [vonNeumannEntropy]

/-- `M Mᴴ` and `Mᴴ M` have the same nonzero eigenvalues. -/
theorem vonNeumannEntropy_mul_conjTranspose (M : Matrix κ ι ℂ) : vonNeumannEntropy (M * Mᴴ) = vonNeumannEntropy (Mᴴ * M) := by
  rw [vonNeumannEntropy_eq_sum_eigenvalues (isHermitian_mul_conjTranspose_self M),
    vonNeumannEntropy_eq_sum_eigenvalues (isHermitian_conjTranspose_mul_self M)]
  exact congrArg Neg.neg (sum_eigenvalues_mul_conjTranspose_comm (f := fun x => x * Real.logb 2 x) M (zero_mul _))

theorem vonNeumannEntropy_transpose (h : ρ.IsHermitian) : vonNeumannEntropy ρᵀ = vonNeumannEntropy ρ :=
  (vonNeumannEntropy_eq_sum h.isDiagonalization.transpose).trans (vonNeumannEntropy_eq_sum_eigenvalues h).symm

theorem vonNeumannEntropy_submatrix (h : ρ.IsHermitian) (e : κ ≃ ι) :
    vonNeumannEntropy (ρ.submatrix e e) = vonNeumannEntropy ρ := by
  rw [vonNeumannEntropy_eq_sum (h.isDiagonalization.submatrix e), vonNeumannEntropy_eq_sum_eigenvalues h, ← e.sum_comp]

/-- An isometry does not change the entropy. -/
theorem IsIsometry.vonNeumannEntropy_conj {V : Matrix κ ι ℂ} (hV : IsIsometry V) (h : ρ.IsHermitian) :
    vonNeumannEntropy (V * ρ * Vᴴ) = vonNeumannEntropy ρ := by
  have h' := isHermitian_mul_mul_conjTranspose V h
  rw [vonNeumannEntropy, vonNeumannEntropy, h'.self_mul_cfc, h.self_mul_cfc,
    h.cfc_isometry_conj (f := fun x => x * Real.logb 2 x) hV (zero_mul _), trace_mul_cycle, hV.conjTranspose_mul, Matrix.one_mul]

/-- A pure state has no entropy. -/
theorem IsState.vonNeumannEntropy_ketbra {ψ : Ket ι} (h : IsState ψ) : vonNeumannEntropy (ketbra ψ ψ) = 0 := by
  let M : Matrix ι Unit ℂ := of fun i _ => ψ i
  have h₁ : ketbra ψ ψ = M * Mᴴ := by ext; simp [M, mul_apply, ketbra_apply]
  have h₂ : Mᴴ * M = diagonal fun _ => ((1 : ℝ) : ℂ) := by ext ⟨⟩ ⟨⟩; exact h.braket_self
  rw [h₁, vonNeumannEntropy_mul_conjTranspose, h₂, vonNeumannEntropy_diagonal]; simp

/-! ## Multiples, products and blocks -/

theorem mul_mul_logb_mul (x y : ℝ) : x * y * Real.logb 2 (x * y) = x * Real.logb 2 x * y + x * (y * Real.logb 2 y) := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  rw [Real.logb_mul hx hy]; ring

theorem vonNeumannEntropy_smul (h : ρ.IsHermitian) (c : ℝ) :
    vonNeumannEntropy (c • ρ) = c * vonNeumannEntropy ρ - c * Real.logb 2 c * ρ.trace.re := by
  rw [vonNeumannEntropy_eq_sum (h.isDiagonalization.smul c), vonNeumannEntropy_eq_sum_eigenvalues h]
  simp only [mul_mul_logb_mul, sum_add_distrib, ← mul_sum, h.sum_eigenvalues, RCLike.re_to_complex]
  ring

/-- The entropy is additive on product states. -/
theorem vonNeumannEntropy_kronecker {σ : Op κ} (hρ : IsDensity ρ) (hσ : IsDensity σ) :
    vonNeumannEntropy (ρ ⊗ₖ σ) = vonNeumannEntropy ρ + vonNeumannEntropy σ := by
  rw [vonNeumannEntropy_eq_sum (hρ.isHermitian.isDiagonalization.kronecker hσ.isHermitian.isDiagonalization),
    vonNeumannEntropy_eq_sum_eigenvalues hρ.isHermitian, vonNeumannEntropy_eq_sum_eigenvalues hσ.isHermitian]
  simp only [Fintype.sum_prod_type, mul_mul_logb_mul, sum_add_distrib, ← mul_sum, ← sum_mul,
    hρ.sum_eigenvalues, hσ.sum_eigenvalues]
  ring

theorem isDiagonalization_controlled {ρ U : α → Op ι} {d : α → ι → ℝ} (h : ∀ a, (ρ a).IsDiagonalization (U a) (d a)) :
    (controlled ρ).IsDiagonalization (controlled U) fun p => d p.1 p.2 :=
  (IsDiagonalization.blockDiagonal h).submatrix (Equiv.prodComm α ι)

theorem cfc_controlled {ρ : α → Op ι} (h : ∀ a, (ρ a).IsHermitian) (f : ℝ → ℝ) :
    cfc f (controlled ρ) = controlled fun a => cfc f (ρ a) :=
  ((isDiagonalization_controlled fun a => (h a).isDiagonalization).cfc f).unique
    (isDiagonalization_controlled fun a => (h a).isDiagonalization_cfc f) fun _ => rfl

/-- `controlled ρ` is the block-diagonal operator ∑ |a⟩⟨a| ⊗ ρ a. -/
theorem vonNeumannEntropy_controlled {ρ : α → Op ι} (h : ∀ a, (ρ a).IsHermitian) :
    vonNeumannEntropy (controlled ρ) = ∑ a, vonNeumannEntropy (ρ a) := by
  simp only [vonNeumannEntropy, cfc_controlled h, controlled_mul, trace_controlled, Complex.re_sum, sum_neg_distrib]

theorem relativeEntropy_controlled {ρ σ : α → Op ι} (hρ : ∀ a, (ρ a).IsHermitian) (hσ : ∀ a, (σ a).IsHermitian) :
    relativeEntropy (controlled ρ) (controlled σ) = ∑ a, relativeEntropy (ρ a) (σ a) := by
  simp only [relativeEntropy, cfc_controlled hρ, cfc_controlled hσ, mul_sub, controlled_mul, trace_sub, trace_controlled,
    ← sum_sub_distrib, Complex.re_sum]

/-- The entropy of a classical-quantum state is that of its classical part plus the mean entropy of its quantum part. -/
theorem vonNeumannEntropy_controlled_smul (p : α → ℝ) {ρ : α → Op ι} (h : ∀ a, IsDensity (ρ a)) :
    vonNeumannEntropy (controlled fun a => p a • ρ a) = -∑ a, p a * Real.logb 2 (p a) + ∑ a, p a * vonNeumannEntropy (ρ a) := by
  rw [vonNeumannEntropy_controlled fun a => (h a).posSemidef.1.real_smul (p a), neg_add_eq_sub, ← sum_sub_distrib]
  exact sum_congr rfl fun a _ => by simp [vonNeumannEntropy_smul (h a).posSemidef.1, (h a).trace_eq_one]

/-! ## The range -/

theorem vonNeumannEntropy_nonneg_of_trace_le (h : ρ.PosSemidef) (h1 : ρ.trace.re ≤ 1) : 0 ≤ vonNeumannEntropy ρ := by
  rw [vonNeumannEntropy_eq_sum_eigenvalues h.1, neg_nonneg]
  exact sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (h.eigenvalues_nonneg i)
    (Real.logb_nonpos one_lt_two (h.eigenvalues_nonneg i) ((h.eigenvalues_le_re_trace i).trans h1))

theorem vonNeumannEntropy_nonneg (h : IsDensity ρ) : 0 ≤ vonNeumannEntropy ρ :=
  vonNeumannEntropy_nonneg_of_trace_le h.posSemidef (by simp [h.trace_eq_one])

/-- The entropy is at most the logarithm of the number of nonzero eigenvalues. -/
theorem vonNeumannEntropy_le_logb_card_support (h : IsDensity ρ) (s : Finset ι)
    (hs : ∀ i ∉ s, h.isHermitian.eigenvalues i = 0) : vonNeumannEntropy ρ ≤ Real.logb 2 s.card := by
  have one := h.sum_eigenvalues
  rw [vonNeumannEntropy_eq_sum_eigenvalues h.isHermitian]
  set p := h.isHermitian.eigenvalues
  have dom : Dominated p fun i => if i ∈ s then (s.card : ℝ)⁻¹ else 0 :=
    ⟨h.posSemidef.eigenvalues_nonneg, fun _ => by positivity, fun i e => hs i fun hi => by
      simp [hi, ne_empty_of_mem hi] at e⟩
  have term (i : ι) : p i * Real.log (if i ∈ s then (s.card : ℝ)⁻¹ else 0) = p i * -Real.log s.card := by
    by_cases hi : i ∈ s
    · simp [hi]
    · simp [hs i hi]
  have total : ∑ i, (if i ∈ s then (s.card : ℝ)⁻¹ else 0) ≤ 1 := by simpa using mul_inv_le_one
  have := dom.gibbs
  simp only [mul_sub, sum_sub_distrib, term, ← sum_mul, one] at this
  simp only [Real.logb, ← mul_div_assoc, ← sum_div, ← neg_div]
  exact div_le_div_of_nonneg_right (by linarith) (Real.log_nonneg one_le_two)

/-- The entropy is at most the logarithm of the dimension. -/
theorem vonNeumannEntropy_le_logb_card (h : IsDensity ρ) : vonNeumannEntropy ρ ≤ Real.logb 2 (Fintype.card ι) :=
  vonNeumannEntropy_le_logb_card_support h univ fun i hi => absurd (mem_univ i) hi

/-- The maximally mixed state attains that bound. -/
theorem vonNeumannEntropy_inv_card_smul_one :
    vonNeumannEntropy ((Fintype.card ι : ℝ)⁻¹ • 1 : Op ι) = Real.logb 2 (Fintype.card ι) := by
  rw [vonNeumannEntropy_eq_sum (isDiagonalization_smul_one (isUnitary_iff_mem.1 isUnitary_one) _)]
  by_cases h : (Fintype.card ι : ℝ) = 0
  · simp [h]
  · simp [← mul_assoc, h]

end Shared.Quantum
