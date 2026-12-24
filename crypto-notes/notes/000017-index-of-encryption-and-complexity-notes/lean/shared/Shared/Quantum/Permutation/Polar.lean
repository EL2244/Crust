import Shared.Quantum.Operators
import Shared.LinearAlgebra.MatrixFunctions

/-! # Linear algebra for Kim's embedding

The projector on the kernel of a matrix `T` and the isometry of its polar decomposition are both given by functions of
`Tᴴ * T`, so they have every symmetry that `T` has. -/

noncomputable section
namespace Shared.Quantum.Kim
open Matrix Finset
open scoped ComplexOrder
variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem normSq_mulVec_eq_re (T : Matrix κ ι ℂ) (ψ : Ket ι) : normSq (T *ᵥ ψ) = (braket ψ ((Tᴴ * T) *ᵥ ψ)).re := by
  rw [normSq_eq_re, braket_mulVec_left, mulVec_mulVec]

omit [Fintype ι] in
theorem real_smul_eq (c : ℝ) (ψ : Ket ι) : c • ψ = (c : ℂ) • ψ := by ext i; simp

theorem normSq_real_smul (c : ℝ) (ψ : Ket ι) : normSq (c • ψ) = c ^ 2 * normSq ψ := by
  rw [real_smul_eq, normSq_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Let `x` be a projection of `p` that keeps nearly all of it. Scaled to the same length, the two are close. -/
theorem normSq_smul_sub_smul_le {p x : Ket ι} {a b δ n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hδ : 0 ≤ δ)
    (hp : normSq (a • p) = n) (hx : normSq (b • x) = n) (projection : (braket p x).re = normSq x)
    (most : normSq p ≤ (1 + δ) * normSq x) : normSq (a • p - b • x) ≤ 2 * δ * n := by
  have inner : (braket (a • p) (b • x)).re = a * b * normSq x := by
    rw [real_smul_eq, real_smul_eq, braket_smul_left, braket_smul_right, ← projection]
    simp [mul_assoc]
  rw [normSq_sub, hp, hx, inner]
  rw [normSq_real_smul] at hp hx
  have h0 := normSq_nonneg x
  rcases le_total a b with h | h
  · have h1 := mul_le_mul_of_nonneg_left most (sq_nonneg a)
    have h2 := mul_le_mul_of_nonneg_left h (mul_nonneg ha h0)
    have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha h 2) (mul_nonneg hδ h0)
    subst hx
    nlinarith
  · have h2 := mul_le_mul_of_nonneg_left h (mul_nonneg hb h0)
    have h3 := mul_nonneg hδ (mul_nonneg (sq_nonneg b) h0)
    subst hx
    nlinarith

omit [Fintype ι] in
theorem gram_submatrix (T : Matrix κ ι ℂ) (τ : κ ≃ κ) (σ : ι ≃ ι) :
    (T.submatrix τ σ)ᴴ * T.submatrix τ σ = (Tᴴ * T).submatrix σ σ := by
  rw [conjTranspose_submatrix, submatrix_mul_equiv]

variable [DecidableEq ι] (T : Matrix κ ι ℂ)

/-- To bound `T`, it is enough to test the common eigenvectors of any commuting Hermitian matrices that commute
with `Tᴴ * T`. -/
theorem normSq_mulVec_le_of_eigenvectors (S : Op ι → Prop) (hermitian : ∀ A, S A → A.IsHermitian)
    (comm : ∀ A B, S A → S B → A * B = B * A) (commT : ∀ A, S A → A * (Tᴴ * T) = Tᴴ * T * A) {c : ℝ}
    (h : ∀ v : Ket ι, (∀ A, S A → ∃ a : ℝ, A *ᵥ v = a • v) → normSq (T *ᵥ v) ≤ c * normSq v) (ψ : Ket ι) :
    normSq (T *ᵥ ψ) ≤ c * normSq ψ := by
  obtain ⟨U, -, d, hd⟩ := exists_simultaneous_diagonalization (A := fun k : Option {A // S A} => k.elim (Tᴴ * T) (·.1))
    (by rintro (_ | A); exacts [isHermitian_conjTranspose_mul_self T, hermitian A A.2])
    (by rintro (_ | A) (_ | B); exacts [rfl, (commT B B.2).symm, commT A A.2, comm A B A.2 B.2])
  have hT : (Tᴴ * T).IsDiagonalization U (d none) := hd none
  have le (i) : d none i ≤ c := by
    have one : normSq (Uᵀ i) = 1 := hT.sum_norm_sq_col i
    have := h (Uᵀ i) fun A hA => ⟨_, (hd (some ⟨A, hA⟩)).mulVec_col i⟩
    rw [normSq_mulVec_eq_re, hT.mulVec_col, real_smul_eq, braket_smul_right, braket_self, one] at this
    simpa using this
  calc normSq (T *ᵥ ψ) = ∑ i, d none i * ‖(Uᴴ *ᵥ ψ) i‖ ^ 2 := (normSq_mulVec_eq_re T ψ).trans (hT.re_dotProduct_mulVec_eq ψ)
    _ ≤ ∑ i, c * ‖(Uᴴ *ᵥ ψ) i‖ ^ 2 := sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (le i) (sq_nonneg _)
    _ = c * normSq ψ := by rw [← mul_sum, hT.sum_norm_sq]; rfl

/-! ## The projector on the kernel -/

def kernelProjection : Op ι := cfc (fun x : ℝ => if x = 0 then 1 else 0) (Tᴴ * T)

theorem conjTranspose_kernelProjection : (kernelProjection T)ᴴ = kernelProjection T := isHermitian_cfc _ _

theorem mulVec_kernelProjection (ψ : Ket ι) : T *ᵥ kernelProjection T *ᵥ ψ = 0 := by
  have hG := isHermitian_conjTranspose_mul_self T
  have : Tᴴ * T * kernelProjection T = 0 := by
    rw [kernelProjection, hG.self_mul_cfc, ← hG.cfc_zero]
    exact hG.cfc_congr fun i => by split_ifs with h <;> simp [h]
  rw [← normSq_eq_zero, normSq_mulVec_eq_re, mulVec_mulVec, this]
  simp

theorem kernelProjection_mulVec_eq_self {ψ : Ket ι} : kernelProjection T *ᵥ ψ = ψ ↔ T *ᵥ ψ = 0 := by
  refine ⟨fun h => by rw [← h, mulVec_kernelProjection], fun h => ?_⟩
  rw [kernelProjection, (isHermitian_conjTranspose_mul_self T).cfc_mulVec (c := 0) (by simp [← mulVec_mulVec, h])]
  simp

theorem kernelProjection_mulVec_eq_zero {ψ : Ket ι} : kernelProjection T *ᵥ ψ = 0 ↔ ∃ y, ψ = Tᴴ *ᵥ y := by
  have hG := isHermitian_conjTranspose_mul_self T
  constructor
  · refine fun h => ⟨T *ᵥ cfc (fun x : ℝ => x⁻¹) (Tᴴ * T) *ᵥ ψ, ?_⟩
    have : Tᴴ * T * cfc (fun x : ℝ => x⁻¹) (Tᴴ * T) = 1 - kernelProjection T := by
      rw [kernelProjection, hG.self_mul_cfc, ← hG.cfc_one, ← hG.cfc_sub]
      exact hG.cfc_congr fun i => by split_ifs with h <;> simp [h]
    rw [mulVec_mulVec, mulVec_mulVec, this, sub_mulVec, h, one_mulVec, sub_zero]
  · rintro ⟨y, rfl⟩
    rw [← normSq_eq_zero, normSq_eq_re, braket_mulVec_left, braket_mulVec_left, conjTranspose_conjTranspose,
      conjTranspose_kernelProjection, mulVec_kernelProjection]
    simp

theorem kernelProjection_submatrix (τ : κ ≃ κ) (σ : ι ≃ ι) :
    kernelProjection (T.submatrix τ σ) = (kernelProjection T).submatrix σ σ := by
  rw [kernelProjection, gram_submatrix, (isHermitian_conjTranspose_mul_self T).cfc_submatrix_equiv, kernelProjection]

/-! ## The isometry of the polar decomposition -/

def polarPart : Matrix κ ι ℂ := T * cfc (fun x : ℝ => (√x)⁻¹) (Tᴴ * T)

theorem polarPart_mulVec (ψ : Ket ι) : ∃ χ, polarPart T *ᵥ ψ = T *ᵥ χ := ⟨_, (mulVec_mulVec _ _ _).symm⟩

theorem polarPart_submatrix (τ : κ ≃ κ) (σ : ι ≃ ι) : polarPart (T.submatrix τ σ) = (polarPart T).submatrix τ σ := by
  rw [polarPart, gram_submatrix, (isHermitian_conjTranspose_mul_self T).cfc_submatrix_equiv, submatrix_mul_equiv, polarPart]

variable {T}

theorem polarPart_mulVec_of_eigenvector {ψ : Ket ι} {c : ℝ} (h : (Tᴴ * T) *ᵥ ψ = c • ψ) :
    polarPart T *ᵥ ψ = (√c)⁻¹ • T *ᵥ ψ := by
  rw [polarPart, ← mulVec_mulVec, (isHermitian_conjTranspose_mul_self T).cfc_mulVec h, real_smul_eq, real_smul_eq, mulVec_smul]

theorem isIsometry_polarPart (injective : ∀ ψ, T *ᵥ ψ = 0 → ψ = 0) : IsIsometry (polarPart T) := by
  have hG := isHermitian_conjTranspose_mul_self T
  have pos : (Tᴴ * T).PosDef := .of_re_dotProduct_pos hG fun ψ hψ =>
    ((normSq_nonneg (T *ᵥ ψ)).lt_of_ne' fun h => hψ (injective ψ (normSq_eq_zero.1 h))).trans_eq (normSq_mulVec_eq_re T ψ)
  rw [IsIsometry, polarPart, conjTranspose_mul, (isHermitian_cfc _ _).eq, Matrix.mul_assoc, ← Matrix.mul_assoc Tᴴ,
    hG.self_mul_cfc, ← hG.cfc_mul, ← hG.cfc_one]
  refine pos.cfc_congr fun x hx => ?_
  rw [mul_left_comm, ← mul_inv, Real.mul_self_sqrt hx.le, mul_inv_cancel₀ hx.ne']

/-! ## Observables that `T` carries to observables -/

variable {B : Op ι} {B' : Op κ}

omit [DecidableEq ι] in
theorem gram_mul_comm (hB : Bᴴ = B) (hB' : B'ᴴ = B') (h : T * B = B' * T) : Tᴴ * T * B = B * (Tᴴ * T) := by
  have h' : B * Tᴴ = Tᴴ * B' := by simpa [hB, hB'] using congrArg conjTranspose h
  rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, ← h', Matrix.mul_assoc]

theorem kernelProjection_mul_comm (hB : Bᴴ = B) (hB' : B'ᴴ = B') (h : T * B = B' * T) :
    kernelProjection T * B = B * kernelProjection T :=
  (isHermitian_conjTranspose_mul_self T).commute_cfc (gram_mul_comm hB hB' h) _

theorem polarPart_mul_comm (hB : Bᴴ = B) (hB' : B'ᴴ = B') (h : T * B = B' * T) : polarPart T * B = B' * polarPart T := by
  rw [polarPart, Matrix.mul_assoc, ((isHermitian_conjTranspose_mul_self T).commute_cfc (gram_mul_comm hB hB' h) _).eq,
    ← Matrix.mul_assoc, h, Matrix.mul_assoc]

theorem mul_proj_eq_proj_mul [DecidableEq κ] {p : ι → Prop} {q : κ → Prop} :
    T * proj p = proj q * T ↔ ∀ k i, T k i ≠ 0 → (p i ↔ q k) := by
  rw [← Matrix.ext_iff]
  refine forall_congr' fun k => forall_congr' fun i => ?_
  rw [proj, proj, mul_diagonal, diagonal_mul]
  by_cases hp : p i <;> by_cases hq : q k <;> simp [hp, hq, @eq_comm ℂ 0]

end Shared.Quantum.Kim
