import Shared.LinearAlgebra.Spectral

/-! # Functions of a Hermitian matrix

Mathlib's `cfc f A` applies `f` to the eigenvalues. It can be computed from any diagonalization (`IsDiagonalization.cfc`),
so identities between functions on the eigenvalues become identities between matrices. As the spectrum is finite, the
rules here need none of the continuity that Mathlib's general rules ask for. -/

noncomputable section

open scoped ComplexOrder
open RCLike (re)
open Kronecker

namespace Matrix

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {A B U V : Matrix n n 𝕜}
  {d : n → ℝ} {f g : ℝ → ℝ}

/-- `A X = X B` exactly when `X` joins only eigenvectors with equal eigenvalues. -/
theorem IsDiagonalization.mul_eq_mul_iff {B V : Matrix m m 𝕜} {e : m → ℝ} (h : A.IsDiagonalization U d)
    (h' : B.IsDiagonalization V e) {X : Matrix n m 𝕜} : A * X = X * B ↔ ∀ i j, (Uᴴ * X * V) i j ≠ 0 → d i = e j := by
  have h₁ : Uᴴ * (A * X) * V = diagonal (fun i => (d i : 𝕜)) * (Uᴴ * X * V) := by
    rw [← Matrix.mul_assoc, h.conjTranspose_mul_eq]; simp only [Matrix.mul_assoc]
  have h₂ : Uᴴ * (X * B) * V = Uᴴ * X * V * diagonal fun j => (e j : 𝕜) := by simp only [Matrix.mul_assoc, h'.mul_eq]
  have back (Y : Matrix n m 𝕜) : U * (Uᴴ * Y * V) * Vᴴ = Y := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h.mul_conjTranspose_self, Matrix.one_mul, Matrix.mul_assoc,
      h'.mul_conjTranspose_self, Matrix.mul_one]
  have : A * X = X * B ↔ Uᴴ * (A * X) * V = Uᴴ * (X * B) * V :=
    ⟨fun k => by rw [k], fun k => by rw [← back (A * X), k, back]⟩
  rw [this, h₁, h₂, ← Matrix.ext_iff]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [diagonal_mul, mul_diagonal, mul_comm, mul_eq_mul_left_iff, RCLike.ofReal_inj, or_iff_not_imp_right]

/-- Every diagonalization of `A` gives one of `f(A)`. -/
protected theorem IsDiagonalization.cfc (h : A.IsDiagonalization U d) (f : ℝ → ℝ) :
    (cfc f A).IsDiagonalization U fun i => f (d i) := by
  have h₀ := h.isHermitian.isDiagonalization
  have k := (h₀.mul_eq_mul_iff h (X := 1)).1 (by rw [Matrix.mul_one, Matrix.one_mul])
  have h₁ : (cfc f A).IsDiagonalization _ fun i => f (h.isHermitian.eigenvalues i) := ⟨h₀.1, h.isHermitian.cfc_eq f⟩
  have := (h₁.mul_eq_mul_iff (e := fun i => f (d i)) ⟨h.1, rfl⟩ (X := 1)).2 fun i j hij => congrArg f (k i j hij)
  rw [Matrix.mul_one, Matrix.one_mul] at this
  exact ⟨h.1, this⟩

theorem IsDiagonalization.cfc_eq (h : A.IsDiagonalization U d) (f : ℝ → ℝ) :
    cfc f A = U * diagonal (fun i => (f (d i) : 𝕜)) * Uᴴ := (h.cfc f).eq

/-- A sum over the eigenvalues may be computed from any diagonalization. -/
theorem IsDiagonalization.sum_eigenvalues (h : A.IsDiagonalization U d) (f : ℝ → ℝ) :
    ∑ i, f (h.isHermitian.eigenvalues i) = ∑ i, f (d i) :=
  (h.isHermitian.isDiagonalization.cfc f).re_trace_eq.symm.trans (h.cfc f).re_trace_eq

theorem IsDiagonalization.forall_eigenvalues_iff (h : A.IsDiagonalization U d) (p : ℝ → Prop) :
    (∀ i, p (h.isHermitian.eigenvalues i)) ↔ ∀ i, p (d i) := by
  have k (x : ℝ) : (∃ i, h.isHermitian.eigenvalues i = x) ↔ ∃ i, d i = x := by
    simpa only [RCLike.ofReal_inj] using (h.isHermitian.hasEigenvalue_iff (μ := x)).symm.trans h.hasEigenvalue_iff
  exact ⟨fun hp i => ((k _).2 ⟨i, rfl⟩).elim fun j e => e ▸ hp j, fun hp i => ((k _).1 ⟨i, rfl⟩).elim fun j e => e ▸ hp j⟩

/-! ## First rules -/

theorem isHermitian_cfc (A : Matrix n n 𝕜) (f : ℝ → ℝ) : (cfc f A).IsHermitian := cfc_predicate f A

theorem IsHermitian.posSemidef_cfc (hA : A.IsHermitian) (h : ∀ i, 0 ≤ f (hA.eigenvalues i)) : (cfc f A).PosSemidef :=
  (hA.isDiagonalization.cfc f).posSemidef_iff.2 h

theorem IsHermitian.cfc_congr (hA : A.IsHermitian) (h : ∀ i, f (hA.eigenvalues i) = g (hA.eigenvalues i)) :
    cfc f A = cfc g A := (hA.isDiagonalization.cfc f).unique (hA.isDiagonalization.cfc g) h

theorem PosSemidef.cfc_congr (hA : A.PosSemidef) (h : ∀ x, 0 ≤ x → f x = g x) : cfc f A = cfc g A :=
  hA.1.cfc_congr fun i => h _ (hA.eigenvalues_nonneg i)

theorem PosDef.cfc_congr (hA : A.PosDef) (h : ∀ x, 0 < x → f x = g x) : cfc f A = cfc g A :=
  hA.1.cfc_congr fun i => h _ (hA.eigenvalues_pos i)

theorem cfc_diagonal (d : n → ℝ) (f : ℝ → ℝ) :
    cfc f (diagonal fun i => (d i : 𝕜)) = diagonal fun i => (f (d i) : 𝕜) :=
  ((isDiagonalization_diagonal d).cfc f).unique (isDiagonalization_diagonal _) fun _ => rfl

theorem cfc_smul_one (c : ℝ) (f : ℝ → ℝ) : cfc f (c • 1 : Matrix n n 𝕜) = f c • 1 :=
  ((isDiagonalization_smul_one (one_mem _) c).cfc f).unique (isDiagonalization_smul_one (one_mem _) _) fun _ => rfl

theorem cfc_one_eq_smul (f : ℝ → ℝ) : cfc f (1 : Matrix n n 𝕜) = f 1 • 1 := by rw [← cfc_smul_one, one_smul]

theorem cfc_zero_eq_smul (f : ℝ → ℝ) : cfc f (0 : Matrix n n 𝕜) = f 0 • 1 := by rw [← cfc_smul_one, zero_smul]

/-! ## The calculus -/

namespace IsHermitian

variable (hA : A.IsHermitian)
include hA

theorem isDiagonalization_cfc (f : ℝ → ℝ) : (cfc f A).IsDiagonalization hA.eigenvectors fun i => f (hA.eigenvalues i) :=
  hA.isDiagonalization.cfc f

/-- `f(A)` is the matrix with the eigenvectors of `A` and the eigenvalues `f λ`. -/
theorem cfc_eq_of (h : B.IsDiagonalization hA.eigenvectors fun i => f (hA.eigenvalues i)) : cfc f A = B :=
  (hA.isDiagonalization_cfc f).unique h fun _ => rfl

theorem cfc_id : cfc (fun x : ℝ => x) A = A := hA.cfc_eq_of hA.isDiagonalization

theorem cfc_const (c : ℝ) : cfc (fun _ : ℝ => c) A = c • 1 :=
  hA.cfc_eq_of (isDiagonalization_smul_one hA.isDiagonalization.1 c)

theorem cfc_one : cfc (fun _ : ℝ => 1) A = 1 := by rw [hA.cfc_const, one_smul]

theorem cfc_zero : cfc (fun _ : ℝ => 0) A = 0 := by rw [hA.cfc_const, zero_smul]

theorem cfc_add (f g : ℝ → ℝ) : cfc (fun x : ℝ => f x + g x) A = cfc f A + cfc g A :=
  hA.cfc_eq_of ((hA.isDiagonalization_cfc f).add (hA.isDiagonalization_cfc g))

theorem cfc_sub (f g : ℝ → ℝ) : cfc (fun x : ℝ => f x - g x) A = cfc f A - cfc g A :=
  hA.cfc_eq_of ((hA.isDiagonalization_cfc f).sub (hA.isDiagonalization_cfc g))

theorem cfc_mul (f g : ℝ → ℝ) : cfc (fun x : ℝ => f x * g x) A = cfc f A * cfc g A :=
  hA.cfc_eq_of ((hA.isDiagonalization_cfc f).mul (hA.isDiagonalization_cfc g))

theorem cfc_neg (f : ℝ → ℝ) : cfc (fun x : ℝ => -f x) A = -cfc f A := hA.cfc_eq_of (hA.isDiagonalization_cfc f).neg

theorem cfc_const_mul (c : ℝ) (f : ℝ → ℝ) : cfc (fun x : ℝ => c * f x) A = c • cfc f A :=
  hA.cfc_eq_of ((hA.isDiagonalization_cfc f).smul c)

theorem cfc_pow (f : ℝ → ℝ) (k : ℕ) : cfc (fun x : ℝ => f x ^ k) A = cfc f A ^ k :=
  hA.cfc_eq_of ((hA.isDiagonalization_cfc f).pow k)

theorem cfc_pow_id (k : ℕ) : cfc (fun x : ℝ => x ^ k) A = A ^ k := hA.cfc_eq_of (hA.isDiagonalization.pow k)

theorem cfc_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) :
    cfc (fun x : ℝ => ∑ k ∈ s, f k x) A = ∑ k ∈ s, cfc (f k) A :=
  hA.cfc_eq_of (IsDiagonalization.sum hA.isDiagonalization.1 s fun k _ => hA.isDiagonalization_cfc (f k))

theorem self_mul_cfc (f : ℝ → ℝ) : A * cfc f A = cfc (fun x : ℝ => x * f x) A :=
  .symm <| hA.cfc_eq_of (hA.isDiagonalization.mul (hA.isDiagonalization_cfc f))

theorem cfc_mul_self (f : ℝ → ℝ) : cfc f A * A = cfc (fun x : ℝ => f x * x) A :=
  .symm <| hA.cfc_eq_of ((hA.isDiagonalization_cfc f).mul hA.isDiagonalization)

theorem cfc_inv (hf : ∀ i, f (hA.eigenvalues i) ≠ 0) : cfc (fun x : ℝ => (f x)⁻¹) A = (cfc f A)⁻¹ :=
  hA.cfc_eq_of ((hA.isDiagonalization_cfc f).inv hf)

theorem cfc_cfc (f g : ℝ → ℝ) : cfc g (cfc f A) = cfc (fun x : ℝ => g (f x)) A :=
  .symm <| hA.cfc_eq_of ((hA.isDiagonalization_cfc f).cfc g)

theorem smul_cfc (c : ℝ) (f : ℝ → ℝ) : cfc f (c • A) = cfc (fun x : ℝ => f (c * x)) A :=
  .symm <| hA.cfc_eq_of ((hA.isDiagonalization.smul c).cfc f)

theorem neg_cfc (f : ℝ → ℝ) : cfc f (-A) = cfc (fun x : ℝ => f (-x)) A :=
  .symm <| hA.cfc_eq_of (hA.isDiagonalization.neg.cfc f)

theorem add_smul_one_cfc (c : ℝ) (f : ℝ → ℝ) : cfc f (A + c • 1) = cfc (fun x : ℝ => f (x + c)) A :=
  .symm <| hA.cfc_eq_of ((hA.isDiagonalization.add (isDiagonalization_smul_one hA.isDiagonalization.1 c)).cfc f)

theorem trace_cfc (f : ℝ → ℝ) : (cfc f A).trace = ∑ i, (f (hA.eigenvalues i) : 𝕜) := (hA.isDiagonalization_cfc f).trace_eq

theorem re_trace_cfc (f : ℝ → ℝ) : re (cfc f A).trace = ∑ i, f (hA.eigenvalues i) :=
  (hA.isDiagonalization_cfc f).re_trace_eq

theorem posDef_cfc (h : ∀ i, 0 < f (hA.eigenvalues i)) : (cfc f A).PosDef := (hA.isDiagonalization_cfc f).posDef_iff.2 h

/-- If `A X = X B` then `f(A) X = X f(B)`. -/
theorem cfc_mul_eq_mul_cfc {B : Matrix m m 𝕜} (hB : B.IsHermitian) {X : Matrix n m 𝕜} (h : A * X = X * B) (f : ℝ → ℝ) :
    cfc f A * X = X * cfc f B :=
  ((hA.isDiagonalization_cfc f).mul_eq_mul_iff (hB.isDiagonalization_cfc f)).2 fun i j hij =>
    congrArg f ((hA.isDiagonalization.mul_eq_mul_iff hB.isDiagonalization).1 h i j hij)

/-- Whatever commutes with `A` commutes with `f(A)`. -/
theorem commute_cfc (h : Commute A B) (f : ℝ → ℝ) : Commute (cfc f A) B := hA.cfc_mul_eq_mul_cfc hA h f

theorem cfc_mul_comm (f g : ℝ → ℝ) : cfc f A * cfc g A = cfc g A * cfc f A :=
  hA.commute_cfc (hA.commute_cfc (Commute.refl A) g).symm f

/-- On an eigenvector with the eigenvalue `c`, the matrix `f(A)` acts as `f c`. -/
theorem cfc_mulVec {v : n → 𝕜} {c : ℝ} (h : A *ᵥ v = c • v) (f : ℝ → ℝ) : cfc f A *ᵥ v = f c • v := by
  have := hA.cfc_mul_eq_mul_cfc (m := Unit) (isHermitian_one.real_smul c) (X := of fun i _ => v i)
    (by rw [Matrix.mul_smul, Matrix.mul_one]; exact Matrix.ext fun i _ => congrFun h i) f
  rw [cfc_smul_one, Matrix.mul_smul, Matrix.mul_one] at this
  exact funext fun i => congrFun₂ this i ()

theorem cfc_unitary_conj (hU : U ∈ unitaryGroup n 𝕜) (f : ℝ → ℝ) : cfc f (U * A * Uᴴ) = U * cfc f A * Uᴴ :=
  ((hA.isDiagonalization.unitary_conj hU).cfc f).unique ((hA.isDiagonalization_cfc f).unitary_conj hU) fun _ => rfl

/-- An isometry adds only zero eigenvalues. -/
theorem cfc_isometry_conj {V : Matrix m n 𝕜} (hV : Vᴴ * V = 1) (hf : f 0 = 0) :
    cfc f (V * A * Vᴴ) = V * cfc f A * Vᴴ := by
  have hB := isHermitian_mul_mul_conjTranspose V hA
  have e : f = fun x => f x / x * x := funext fun x => by by_cases hx : x = 0 <;> simp [hx, hf]
  have := hB.cfc_mul_eq_mul_cfc hA (X := V) (by rw [Matrix.mul_assoc, hV, Matrix.mul_one]) fun x => f x / x
  rw [e, ← hB.cfc_mul_self, ← hA.cfc_mul_self]
  simp only [← Matrix.mul_assoc, this]

theorem cfc_transpose (f : ℝ → ℝ) : cfc f Aᵀ = (cfc f A)ᵀ :=
  (hA.isDiagonalization.transpose.cfc f).unique (hA.isDiagonalization_cfc f).transpose fun _ => rfl

theorem cfc_submatrix_equiv (σ : m ≃ n) (f : ℝ → ℝ) : cfc f (A.submatrix σ σ) = (cfc f A).submatrix σ σ :=
  ((hA.isDiagonalization.submatrix σ).cfc f).unique ((hA.isDiagonalization_cfc f).submatrix σ) fun _ => rfl

theorem cfc_kronecker_one (f : ℝ → ℝ) : cfc f (A ⊗ₖ (1 : Matrix m m 𝕜)) = cfc f A ⊗ₖ (1 : Matrix m m 𝕜) :=
  have h := isDiagonalization_one (one_mem (unitaryGroup m 𝕜))
  ((hA.isDiagonalization.kronecker h).cfc f).unique ((hA.isDiagonalization_cfc f).kronecker h) fun _ => by
    rw [mul_one, mul_one]

theorem cfc_one_kronecker (f : ℝ → ℝ) : cfc f ((1 : Matrix m m 𝕜) ⊗ₖ A) = (1 : Matrix m m 𝕜) ⊗ₖ cfc f A :=
  have h := isDiagonalization_one (one_mem (unitaryGroup m 𝕜))
  ((h.kronecker hA.isDiagonalization).cfc f).unique (h.kronecker (hA.isDiagonalization_cfc f)) fun _ => by
    rw [one_mul, one_mul]

/-- `tr f(A) g(B)` in terms of the overlaps of the eigenvectors. -/
theorem trace_cfc_mul_cfc (hB : B.IsHermitian) (f g : ℝ → ℝ) : (cfc f A * cfc g B).trace =
    ((∑ i, ∑ j, f (hA.eigenvalues i) * g (hB.eigenvalues j) * ‖(hA.eigenvectorsᴴ * hB.eigenvectors) i j‖ ^ 2 : ℝ) : 𝕜) := by
  have h := (hB.isDiagonalization_cfc g).unitary_conj (V := hA.eigenvectorsᴴ) (Unitary.star_mem hA.isDiagonalization.1)
  rw [conjTranspose_conjTranspose] at h
  rw [(hA.isDiagonalization_cfc f).trace_mul_eq, RCLike.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h.apply_eq, Finset.mul_sum, RCLike.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [RCLike.star_def, RCLike.mul_conj, RCLike.ofReal_mul, RCLike.ofReal_mul, RCLike.ofReal_pow, mul_assoc]

end IsHermitian

theorem PosDef.cfc_inv (hA : A.PosDef) : cfc (fun x : ℝ => x⁻¹) A = A⁻¹ :=
  hA.1.cfc_eq_of (hA.1.isDiagonalization.inv fun i => (hA.eigenvalues_pos i).ne')

/-- `f(X Xᴴ) X = X f(Xᴴ X)`. -/
theorem cfc_mul_conjTranspose_mul (X : Matrix m n 𝕜) (f : ℝ → ℝ) : cfc f (X * Xᴴ) * X = X * cfc f (Xᴴ * X) :=
  (isHermitian_mul_conjTranspose_self X).cfc_mul_eq_mul_cfc (isHermitian_conjTranspose_mul_self X) (Matrix.mul_assoc ..) f

/-- `X Xᴴ` and `Xᴴ X` have the same nonzero eigenvalues, with multiplicity. -/
theorem sum_eigenvalues_mul_conjTranspose_comm (X : Matrix m n 𝕜) (hf : f 0 = 0) :
    ∑ i, f ((isHermitian_mul_conjTranspose_self X).eigenvalues i) =
      ∑ j, f ((isHermitian_conjTranspose_mul_self X).eigenvalues j) := by
  have h₁ := isHermitian_mul_conjTranspose_self X
  have h₂ := isHermitian_conjTranspose_mul_self X
  have e : f = fun x => f x / x * x := funext fun x => by by_cases hx : x = 0 <;> simp [hx, hf]
  rw [← h₁.re_trace_cfc, ← h₂.re_trace_cfc, e, ← h₁.cfc_mul_self, ← h₂.cfc_mul_self, ← Matrix.mul_assoc,
    cfc_mul_conjTranspose_mul, trace_mul_cycle, trace_mul_comm]

/-! ## Square roots -/

open scoped MatrixOrder

theorem posSemidef_sqrt (A : Matrix n n 𝕜) : A.sqrt.PosSemidef := nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg A)

@[simp] theorem conjTranspose_sqrt (A : Matrix n n 𝕜) : A.sqrtᴴ = A.sqrt := (posSemidef_sqrt A).1

@[simp] protected theorem sqrt_one : (1 : Matrix n n 𝕜).sqrt = 1 := CFC.sqrt_one

@[simp] protected theorem sqrt_zero : (0 : Matrix n n 𝕜).sqrt = 0 := CFC.sqrt_zero

namespace PosSemidef

variable (hA : A.PosSemidef)
include hA

theorem sqrt_mul_self : A.sqrt * A.sqrt = A := CFC.sqrt_mul_sqrt_self A hA.nonneg

theorem sq_sqrt : A.sqrt ^ 2 = A := by rw [pow_two, hA.sqrt_mul_self]

/-- A matrix has at most one positive semidefinite square root. -/
theorem sqrt_eq_of_mul_self_eq (h : A * A = B) : B.sqrt = A := CFC.sqrt_unique h hA.nonneg

theorem sqrt_eq_cfc : A.sqrt = cfc Real.sqrt A :=
  (hA.1.posSemidef_cfc fun _ => Real.sqrt_nonneg _).sqrt_eq_of_mul_self_eq <|
    ((hA.1.isDiagonalization_cfc _).mul (hA.1.isDiagonalization_cfc _)).unique hA.1.isDiagonalization fun i =>
      Real.mul_self_sqrt (hA.eigenvalues_nonneg i)

theorem isDiagonalization_sqrt : A.sqrt.IsDiagonalization hA.1.eigenvectors fun i => √(hA.1.eigenvalues i) :=
  hA.sqrt_eq_cfc ▸ hA.1.isDiagonalization_cfc _

theorem sqrt_smul {c : ℝ} (hc : 0 ≤ c) : (c • A).sqrt = √c • A.sqrt :=
  ((posSemidef_sqrt A).smul (Real.sqrt_nonneg c)).sqrt_eq_of_mul_self_eq <| by
    rw [smul_mul_smul_comm, Real.mul_self_sqrt hc, hA.sqrt_mul_self]

theorem sqrt_kronecker {B : Matrix m m 𝕜} (hB : B.PosSemidef) : (A ⊗ₖ B).sqrt = A.sqrt ⊗ₖ B.sqrt :=
  ((posSemidef_sqrt A).kronecker (posSemidef_sqrt B)).sqrt_eq_of_mul_self_eq <| by
    rw [← mul_kronecker_mul, hA.sqrt_mul_self, hB.sqrt_mul_self]

end PosSemidef

theorem IsHermitian.sqrt_mul_self_eq_cfc_abs (hA : A.IsHermitian) : (A * A).sqrt = cfc (fun x : ℝ => |x|) A :=
  (hA.posSemidef_cfc (f := fun x => |x|) fun _ => abs_nonneg _).sqrt_eq_of_mul_self_eq <|
    ((hA.isDiagonalization_cfc _).mul (hA.isDiagonalization_cfc _)).unique (hA.isDiagonalization.mul hA.isDiagonalization)
      fun _ => abs_mul_abs_self _

theorem PosDef.posDef_sqrt (hA : A.PosDef) : A.sqrt.PosDef :=
  hA.posSemidef.isDiagonalization_sqrt.posDef_iff.2 fun i => Real.sqrt_pos.2 (hA.eigenvalues_pos i)

/-- `A^(-1/2) A A^(-1/2) = 1`. -/
theorem PosDef.inv_sqrt_conj (hA : A.PosDef) : A.sqrt⁻¹ * A * A.sqrt⁻¹ = 1 := by
  have h := hA.posDef_sqrt.isUnit_det
  calc A.sqrt⁻¹ * A * A.sqrt⁻¹ = A.sqrt⁻¹ * (A.sqrt * A.sqrt) * A.sqrt⁻¹ := by rw [hA.posSemidef.sqrt_mul_self]
    _ = 1 := by rw [nonsing_inv_mul_cancel_left _ _ h, mul_nonsing_inv _ h]

/-- The positive semidefinite matrices are the Gram matrices. -/
theorem posSemidef_iff_eq_conjTranspose_mul_self : A.PosSemidef ↔ ∃ B : Matrix n n 𝕜, A = Bᴴ * B :=
  ⟨fun h => ⟨A.sqrt, by rw [conjTranspose_sqrt, h.sqrt_mul_self]⟩, fun ⟨B, h⟩ => h ▸ posSemidef_conjTranspose_mul_self B⟩

/-- A Hermitian matrix is the difference of its positive and negative parts, which are orthogonal and sum to `|A|`. -/
theorem IsHermitian.exists_posPart_negPart (hA : A.IsHermitian) : ∃ P N : Matrix n n 𝕜,
    P.PosSemidef ∧ N.PosSemidef ∧ A = P - N ∧ P * N = 0 ∧ N * P = 0 ∧ P + N = cfc (fun x : ℝ => |x|) A := by
  have hP := hA.isDiagonalization_cfc fun x => max x 0
  have hN := hA.isDiagonalization_cfc fun x => max (-x) 0
  have h0 := isDiagonalization_zero hP.1
  have k (x : ℝ) : x = max x 0 - max (-x) 0 ∧ max x 0 * max (-x) 0 = 0 ∧ max x 0 + max (-x) 0 = |x| := by
    obtain h | h := le_total x 0
    · simp [h, abs_of_nonpos h]
    · simp [h, abs_of_nonneg h]
  exact ⟨_, _, hP.posSemidef_iff.2 fun _ => le_max_right _ _, hN.posSemidef_iff.2 fun _ => le_max_right _ _,
    hA.isDiagonalization.unique (hP.sub hN) fun _ => (k _).1, (hP.mul hN).unique h0 fun _ => (k _).2.1,
    (hN.mul hP).unique h0 fun _ => (mul_comm _ _).trans (k _).2.1,
    (hP.add hN).unique (hA.isDiagonalization_cfc _) fun _ => (k _).2.2⟩

end Matrix
