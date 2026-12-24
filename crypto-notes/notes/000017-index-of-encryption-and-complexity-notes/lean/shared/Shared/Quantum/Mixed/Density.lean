import Shared.Quantum.Operators
import Shared.Quantum.Definitions.Mixed
import Shared.LinearAlgebra.MatrixFunctions

/-! # Density matrices, effects and measurements -/

noncomputable section
namespace Shared.Quantum
open Matrix Finset
open scoped Kronecker ComplexOrder
variable {ι κ μ ν α : Type}

/-! ## Positive semidefinite matrices -/

theorem ketbra_tensor (φ : Ket ι) (φ' : Ket μ) (ψ : Ket κ) (ψ' : Ket ν) :
    ketbra (tensor φ ψ) (tensor φ' ψ') = ketbra φ φ' ⊗ₖ ketbra ψ ψ' := by
  ext p q
  simp only [ketbra_apply, tensor_apply, kroneckerMap_apply, star_mul']; ring

theorem conj_ketbra [Fintype ι] (A : Matrix κ ι ℂ) (φ ψ : Ket ι) : A * ketbra φ ψ * Aᴴ = ketbra (A *ᵥ φ) (A *ᵥ ψ) := by
  rw [mul_ketbra, ketbra_mul, conjTranspose_conjTranspose]

variable [Fintype ι] [Fintype κ] {ρ σ M N : Op ι}

theorem posSemidef_ketbra (ψ : Ket ι) : (ketbra ψ ψ).PosSemidef := posSemidef_vecMulVec_self_star ψ

theorem trace_ketbra_self (ψ : Ket ι) : (ketbra ψ ψ).trace = (normSq ψ : ℝ) := by rw [trace_ketbra, braket_self]

theorem exists_eq_mul_conjTranspose (h : ρ.PosSemidef) : ∃ B : Op ι, ρ = B * Bᴴ := by
  classical exact ⟨ρ.sqrt, by rw [conjTranspose_sqrt, h.sqrt_mul_self]⟩

/-- A positive semidefinite matrix is a sum of pure states, not normalized. -/
theorem exists_eq_sum_ketbra (h : ρ.PosSemidef) : ∃ v : ι → Ket ι, ρ = ∑ k, ketbra (v k) (v k) := by
  obtain ⟨B, rfl⟩ := exists_eq_mul_conjTranspose h
  exact ⟨fun k i => B i k, by ext; simp [Matrix.sum_apply, mul_apply, ketbra_apply]⟩

theorem trace_submatrix_equiv (ρ : Op ι) (e : κ ≃ ι) : (ρ.submatrix e e).trace = ρ.trace := e.sum_comp fun i => ρ i i

theorem IsIsometry.trace_conj [DecidableEq ι] {V : Matrix κ ι ℂ} (h : IsIsometry V) (ρ : Op ι) :
    (V * ρ * Vᴴ).trace = ρ.trace := by rw [trace_mul_cycle, h.conjTranspose_mul, Matrix.one_mul]

/-! ## Expectations -/

theorem expectation_comm (M ρ : Op ι) : expectation M ρ = expectation ρ M := by simp only [expectation, trace_mul_comm M]

@[simp] theorem expectation_zero_left (ρ : Op ι) : expectation 0 ρ = 0 := by simp [expectation]

@[simp] theorem expectation_zero_right (M : Op ι) : expectation M 0 = 0 := by simp [expectation]

@[simp] theorem expectation_one_left [DecidableEq ι] (ρ : Op ι) : expectation 1 ρ = ρ.trace.re := by simp [expectation]

@[simp] theorem expectation_one_right [DecidableEq ι] (M : Op ι) : expectation M 1 = M.trace.re := by simp [expectation]

theorem expectation_add_left (M N ρ : Op ι) : expectation (M + N) ρ = expectation M ρ + expectation N ρ := by
  simp [expectation, Matrix.add_mul]

theorem expectation_add_right (M ρ σ : Op ι) : expectation M (ρ + σ) = expectation M ρ + expectation M σ := by
  simp [expectation, Matrix.mul_add]

theorem expectation_sub_left (M N ρ : Op ι) : expectation (M - N) ρ = expectation M ρ - expectation N ρ := by
  simp [expectation, Matrix.sub_mul]

theorem expectation_sub_right (M ρ σ : Op ι) : expectation M (ρ - σ) = expectation M ρ - expectation M σ := by
  simp [expectation, Matrix.mul_sub]

theorem expectation_smul_left (c : ℝ) (M ρ : Op ι) : expectation (c • M) ρ = c * expectation M ρ := by simp [expectation]

theorem expectation_smul_right (c : ℝ) (M ρ : Op ι) : expectation M (c • ρ) = c * expectation M ρ := by simp [expectation]

theorem expectation_sum_left (s : Finset α) (M : α → Op ι) (ρ : Op ι) :
    expectation (∑ a ∈ s, M a) ρ = ∑ a ∈ s, expectation (M a) ρ := by
  simp only [expectation, Matrix.sum_mul, trace_sum, Complex.re_sum]

theorem expectation_sum_right (s : Finset α) (M : Op ι) (ρ : α → Op ι) :
    expectation M (∑ a ∈ s, ρ a) = ∑ a ∈ s, expectation M (ρ a) := by
  simp only [expectation, Matrix.mul_sum, trace_sum, Complex.re_sum]

/-- An operator can be moved from the state to the measurement. -/
theorem expectation_conj (M : Op κ) (A : Matrix κ ι ℂ) (ρ : Op ι) :
    expectation M (A * ρ * Aᴴ) = expectation (Aᴴ * M * A) ρ := by
  rw [expectation, expectation, ← Matrix.mul_assoc, trace_mul_comm]; simp only [Matrix.mul_assoc]

theorem expectation_ketbra (M : Op ι) (ψ : Ket ι) : expectation M (ketbra ψ ψ) = (braket ψ (M *ᵥ ψ)).re := by
  rw [expectation, mul_ketbra, trace_ketbra]

theorem expectation_projection_ketbra (h : IsStarProjection M) (ψ : Ket ι) : expectation M (ketbra ψ ψ) = normSq (M *ᵥ ψ) := by
  rw [expectation_ketbra, normSq_projection_mulVec h]

/-- On a pure state, the rule for density matrices is Born's rule. -/
theorem expectation_proj_ketbra [DecidableEq ι] (E : ι → Prop) (ψ : Ket ι) :
    expectation (proj E) (ketbra ψ ψ) = outcomeProb ψ E := by
  rw [expectation_projection_ketbra (isProjection_proj E), outcomeProb_eq_normSq]

theorem expectation_ketbra_ketbra (φ ψ : Ket ι) : expectation (ketbra φ φ) (ketbra ψ ψ) = ‖braket φ ψ‖ ^ 2 := by
  rw [expectation_ketbra, ketbra_mulVec, braket_smul_right, ← star_braket φ ψ, Complex.star_def, Complex.mul_conj,
    Complex.ofReal_re, Complex.sq_norm]

theorem expectation_proj [DecidableEq ι] (E : ι → Prop) [DecidablePred E] (ρ : Op ι) :
    expectation (proj E) ρ = ∑ i, if E i then (ρ i i).re else 0 := by
  rw [expectation, trace, Complex.re_sum]
  exact sum_congr rfl fun i _ => by by_cases h : E i <;> simp [proj, h]

theorem expectation_submatrix (M ρ : Op ι) (e : κ ≃ ι) :
    expectation (M.submatrix e e) (ρ.submatrix e e) = expectation M ρ := by
  rw [expectation, submatrix_mul_equiv, trace_submatrix_equiv, expectation]

theorem expectation_nonneg (hM : M.PosSemidef) (hρ : ρ.PosSemidef) : 0 ≤ expectation M ρ := by
  obtain ⟨v, rfl⟩ := exists_eq_sum_ketbra hρ
  rw [expectation_sum_right]
  exact sum_nonneg fun k _ => (hM.re_dotProduct_nonneg (v k)).trans_eq (expectation_ketbra M (v k)).symm

theorem expectation_mono_left (h : (N - M).PosSemidef) (hρ : ρ.PosSemidef) : expectation M ρ ≤ expectation N ρ :=
  sub_nonneg.1 (expectation_sub_left N M ρ ▸ expectation_nonneg h hρ)

theorem expectation_mono_right (hM : M.PosSemidef) (h : (σ - ρ).PosSemidef) : expectation M ρ ≤ expectation M σ :=
  sub_nonneg.1 (expectation_sub_right M σ ρ ▸ expectation_nonneg hM h)

/-- For Hermitian matrices, taking the real part loses nothing. -/
theorem ofReal_expectation (hM : M.IsHermitian) (hρ : ρ.IsHermitian) : (expectation M ρ : ℂ) = (M * ρ).trace :=
  Complex.conj_eq_iff_re.1 <| by
    rw [← Complex.star_def, ← trace_conjTranspose, Matrix.conjTranspose_mul, hM.eq, hρ.eq, trace_mul_comm]

theorem expectation_kronecker (hM : M.IsHermitian) (hρ : ρ.IsHermitian) (N τ : Op κ) :
    expectation (M ⊗ₖ N) (ρ ⊗ₖ τ) = expectation M ρ * expectation N τ := by
  rw [expectation, ← mul_kronecker_mul, trace_kronecker, ← ofReal_expectation hM hρ, Complex.re_ofReal_mul]; rfl

/-! ## Density matrices -/

theorem IsDensity.isHermitian (h : IsDensity ρ) : ρ.IsHermitian := h.posSemidef.isHermitian

theorem IsDensity.re_trace (h : IsDensity ρ) : ρ.trace.re = 1 := by rw [h.trace_eq_one, Complex.one_re]

theorem IsDensity.nonempty (h : IsDensity ρ) : Nonempty ι := by
  by_contra hι
  have := not_nonempty_iff.1 hι
  simpa [trace] using h.trace_eq_one

theorem isDensity_ketbra_iff {ψ : Ket ι} : IsDensity (ketbra ψ ψ) ↔ IsState ψ :=
  ⟨fun h => by simpa [trace_ketbra_self, IsState] using h.re_trace,
    fun h => ⟨posSemidef_ketbra ψ, (trace_ketbra ψ ψ).trans h.braket_self⟩⟩

theorem IsState.isDensity {ψ : Ket ι} (h : IsState ψ) : IsDensity (ketbra ψ ψ) := isDensity_ketbra_iff.2 h

/-- A mixture of states is a state. -/
theorem isDensity_sum {s : Finset α} {p : α → ℝ} {ρ : α → Op ι} (hp : ∀ a ∈ s, 0 ≤ p a) (total : ∑ a ∈ s, p a = 1)
    (h : ∀ a ∈ s, IsDensity (ρ a)) : IsDensity (∑ a ∈ s, p a • ρ a) where
  posSemidef := posSemidef_sum s fun a ha => (h a ha).posSemidef.smul (hp a ha)
  trace_eq_one := by
    rw [trace_sum, ← Complex.ofReal_one, ← total, Complex.ofReal_sum]
    exact sum_congr rfl fun a ha => by simp [(h a ha).trace_eq_one]

theorem IsDensity.kronecker {τ : Op κ} (hρ : IsDensity ρ) (hτ : IsDensity τ) : IsDensity (ρ ⊗ₖ τ) :=
  ⟨hρ.posSemidef.kronecker hτ.posSemidef, by rw [trace_kronecker, hρ.trace_eq_one, hτ.trace_eq_one, one_mul]⟩

theorem IsDensity.submatrix (h : IsDensity ρ) (e : κ ≃ ι) : IsDensity (ρ.submatrix e e) :=
  ⟨h.posSemidef.submatrix e, (trace_submatrix_equiv ρ e).trans h.trace_eq_one⟩

theorem IsDensity.reindex (h : IsDensity ρ) (e : ι ≃ κ) : IsDensity (reindex e e ρ) := h.submatrix e.symm

theorem ofReal_re_trace (h : ρ.PosSemidef) : (ρ.trace.re : ℂ) = ρ.trace :=
  Complex.ext rfl (Complex.nonneg_iff.1 h.trace_nonneg).2

theorem re_trace_nonneg (h : ρ.PosSemidef) : 0 ≤ ρ.trace.re := (Complex.nonneg_iff.1 h.trace_nonneg).1

theorem eq_zero_of_re_trace (h : ρ.PosSemidef) (h0 : ρ.trace.re = 0) : ρ = 0 := by
  have := ofReal_re_trace h
  obtain ⟨B, rfl⟩ := exists_eq_mul_conjTranspose h
  rw [h0] at this
  simp [trace_mul_conjTranspose_self_eq_zero_iff.1 this.symm]

/-- Normalizing the result of a measurement. -/
theorem isDensity_normalize (h : ρ.PosSemidef) (h0 : ρ.trace.re ≠ 0) : IsDensity (ρ.trace.re⁻¹ • ρ) :=
  ⟨h.smul (inv_nonneg.2 (re_trace_nonneg h)), by
    rw [trace_smul, ← ofReal_re_trace h, Complex.ofReal_re, Complex.real_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ h0]; rfl⟩

variable [DecidableEq ι]

theorem IsDensity.conj {V : Matrix κ ι ℂ} (h : IsDensity ρ) (hV : IsIsometry V) : IsDensity (V * ρ * Vᴴ) :=
  ⟨h.posSemidef.mul_mul_conjTranspose_same V, (hV.trace_conj ρ).trans h.trace_eq_one⟩

/-- A probability distribution is a diagonal state. -/
theorem isDensity_diagonal {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (total : ∑ i, p i = 1) : IsDensity (diagonal fun i => (p i : ℂ)) :=
  ⟨posSemidef_diagonal_iff.2 fun i => Complex.nonneg_iff.2 ⟨hp i, rfl⟩, by
    rw [trace_diagonal, ← Complex.ofReal_sum, total, Complex.ofReal_one]⟩

/-- The maximally mixed state. -/
theorem isDensity_maximallyMixed [Nonempty ι] : IsDensity ((Fintype.card ι : ℝ)⁻¹ • (1 : Op ι)) := by
  simpa using isDensity_normalize (PosSemidef.one (n := ι) (R := ℂ)) (by simp)

theorem IsDensity.eigenvalues_nonneg (h : IsDensity ρ) (i : ι) : 0 ≤ h.isHermitian.eigenvalues i :=
  h.posSemidef.eigenvalues_nonneg i

theorem IsDensity.sum_eigenvalues (h : IsDensity ρ) : ∑ i, h.isHermitian.eigenvalues i = 1 :=
  h.isHermitian.sum_eigenvalues.trans h.re_trace

theorem IsDensity.eigenvalues_le_one (h : IsDensity ρ) (i : ι) : h.isHermitian.eigenvalues i ≤ 1 :=
  (h.posSemidef.eigenvalues_le_re_trace i).trans_eq h.re_trace

theorem isState_eigenvector (h : ρ.IsHermitian) (i : ι) : IsState (h.eigenvectorsᵀ i) := h.isDiagonalization.sum_norm_sq_col i

/-- The spectral decomposition. So every state is a mixture of orthogonal pure states. -/
theorem eq_sum_eigenvectors (h : ρ.IsHermitian) :
    ρ = ∑ i, h.eigenvalues i • ketbra (h.eigenvectorsᵀ i) (h.eigenvectorsᵀ i) := h.isDiagonalization.eq_sum

/-- Some pure state does at least as well as a given mixed state. -/
theorem IsDensity.exists_pure_le (h : IsDensity ρ) (M : Op ι) : ∃ ψ, IsState ψ ∧ expectation M ρ ≤ expectation M (ketbra ψ ψ) := by
  have := h.nonempty
  let v := h.isHermitian.eigenvectorsᵀ
  obtain ⟨i, -, hi⟩ := exists_max_image univ (fun i => expectation M (ketbra (v i) (v i))) univ_nonempty
  refine ⟨_, isState_eigenvector h.isHermitian i, ?_⟩
  conv_lhs => rw [eq_sum_eigenvectors h.isHermitian]
  simp only [expectation_sum_right, expectation_smul_right]
  refine (sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hi j hj) (h.eigenvalues_nonneg j)).trans ?_
  rw [← Finset.sum_mul, h.sum_eigenvalues, one_mul]

/-! ## Effects and measurements -/

open scoped MatrixOrder in
/-- The effects are the matrices between 0 and 1 in the Loewner order. -/
theorem isEffect_iff_le : IsEffect M ↔ 0 ≤ M ∧ M ≤ 1 :=
  ⟨fun h => ⟨h.posSemidef.nonneg, h.le_one⟩, fun h => ⟨h.1.posSemidef, h.2⟩⟩

theorem isEffect_iff_eigenvalues (h : M.IsHermitian) : IsEffect M ↔ ∀ i, 0 ≤ h.eigenvalues i ∧ h.eigenvalues i ≤ 1 := by
  have d := h.isDiagonalization
  have e := ((isDiagonalization_one d.1).sub d).posSemidef_iff
  exact ⟨fun m i => ⟨d.posSemidef_iff.1 m.1 i, sub_nonneg.1 (e.1 m.2 i)⟩,
    fun m => ⟨d.posSemidef_iff.2 fun i => (m i).1, e.2 fun i => sub_nonneg.2 (m i).2⟩⟩

/-- A state is at most the identity. -/
theorem IsDensity.isEffect (h : IsDensity ρ) : IsEffect ρ :=
  (isEffect_iff_eigenvalues h.isHermitian).2 fun i => ⟨h.eigenvalues_nonneg i, h.eigenvalues_le_one i⟩

/-- Replacing a state by the maximally mixed one divides the probability of any outcome by at most the dimension. -/
theorem IsDensity.expectation_le_card_mul (h : IsDensity ρ) (hM : M.PosSemidef) :
    expectation M ρ ≤ Fintype.card ι * expectation M ((Fintype.card ι : ℝ)⁻¹ • 1) := by
  have := h.nonempty
  rw [expectation_smul_right, mul_inv_cancel_left₀ (by simp)]
  exact expectation_mono_right hM h.isEffect.le_one

theorem isEffect_zero : IsEffect (0 : Op ι) := ⟨.zero, by simpa using PosSemidef.one⟩

theorem IsEffect.one_sub (h : IsEffect M) : IsEffect (1 - M) := ⟨h.le_one, by simpa using h.posSemidef⟩

theorem isEffect_one : IsEffect (1 : Op ι) := by simpa using isEffect_zero.one_sub

open scoped MatrixOrder in
theorem isEffect_of_isProjection (h : IsStarProjection M) : IsEffect M := isEffect_iff_le.2 ⟨h.nonneg, h.le_one⟩

theorem isEffect_proj (E : ι → Prop) : IsEffect (proj E) := isEffect_of_isProjection (isProjection_proj E)

theorem IsEffect.conj [DecidableEq κ] {V : Matrix ι κ ℂ} (h : IsEffect M) (hV : IsIsometry V) : IsEffect (Vᴴ * M * V) :=
  ⟨h.posSemidef.conjTranspose_mul_mul_same V, by
    simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hV.conjTranspose_mul] using h.le_one.conjTranspose_mul_mul_same V⟩

theorem IsEffect.kronecker [DecidableEq κ] {N : Op κ} (hM : IsEffect M) (hN : IsEffect N) : IsEffect (M ⊗ₖ N) := by
  refine ⟨hM.posSemidef.kronecker hN.posSemidef, ?_⟩
  have : 1 - M ⊗ₖ N = (1 - M) ⊗ₖ (1 : Op κ) + M ⊗ₖ (1 - N) := by
    rw [sub_eq_iff_eq_add, add_assoc, ← kronecker_add, sub_add_cancel, ← add_kronecker, sub_add_cancel, one_kronecker_one]
  exact this ▸ (hM.le_one.kronecker .one).add (hM.posSemidef.kronecker hN.le_one)

theorem IsEffect.expectation_le_trace (hM : IsEffect M) (hρ : ρ.PosSemidef) : expectation M ρ ≤ ρ.trace.re :=
  (expectation_mono_left hM.le_one hρ).trans_eq (expectation_one_left ρ)

theorem IsEffect.expectation_le_one (hM : IsEffect M) (hρ : IsDensity ρ) : expectation M ρ ≤ 1 :=
  (hM.expectation_le_trace hρ.posSemidef).trans_eq hρ.re_trace

theorem IsDensity.expectation_one_sub (hρ : IsDensity ρ) (M : Op ι) : expectation (1 - M) ρ = 1 - expectation M ρ := by
  rw [expectation_sub_left, expectation_one_left, hρ.re_trace]

variable [Fintype α] {M : α → Op ι}

/-- The probabilities of the outcomes of a measurement add up to the trace. -/
theorem IsPOVM.sum_expectation (h : IsPOVM M) (ρ : Op ι) : ∑ a, expectation (M a) ρ = ρ.trace.re := by
  rw [← expectation_sum_left, h.sum_eq_one, expectation_one_left]

theorem IsPOVM.isEffect_sum (h : IsPOVM M) (s : Finset α) : IsEffect (∑ a ∈ s, M a) := by
  classical
  refine ⟨posSemidef_sum s fun a _ => h.posSemidef a, ?_⟩
  rw [← h.sum_eq_one, ← sum_add_sum_compl s, add_sub_cancel_left]
  exact posSemidef_sum _ fun a _ => h.posSemidef a

theorem IsPOVM.isEffect (h : IsPOVM M) (a : α) : IsEffect (M a) := by simpa using h.isEffect_sum {a}

theorem IsPOVM.conj [DecidableEq κ] {V : Matrix ι κ ℂ} (h : IsPOVM M) (hV : IsIsometry V) : IsPOVM fun a => Vᴴ * M a * V :=
  ⟨fun a => (h.posSemidef a).conjTranspose_mul_mul_same V, by
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, h.sum_eq_one, Matrix.mul_one]; exact hV⟩

/-- Measuring a function of the computational basis. -/
theorem isPOVM_proj (f : ι → α) : IsPOVM fun a => proj fun i => f i = a :=
  ⟨fun _ => (isEffect_proj _).posSemidef, by
    classical
    ext i j
    by_cases h : i = j <;> simp [Matrix.sum_apply, proj, diagonal_apply, one_apply, h]⟩

end Shared.Quantum
