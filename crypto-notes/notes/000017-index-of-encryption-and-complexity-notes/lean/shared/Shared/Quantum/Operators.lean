import Shared.Quantum.Vectors

/-! # Isometries, projectors and the hybrid argument -/

noncomputable section
namespace Shared.Quantum
open Matrix Finset
open scoped Kronecker
variable {ι κ μ ν α : Type}

/-! ## How the basic operators act -/

@[simp] theorem mulVec_ket [Fintype ι] [DecidableEq ι] (A : Matrix κ ι ℂ) (i : ι) : A *ᵥ ket i = fun k => A k i := by
  ext k; simp [mulVec, dotProduct, ket_def]

/-- Operators that agree on the basis are equal. -/
theorem ext_ket [Fintype ι] [DecidableEq ι] {A B : Matrix κ ι ℂ} (h : ∀ i, A *ᵥ ket i = B *ᵥ ket i) : A = B := by
  ext k i; simpa using congrFun (h i) k

theorem braket_mulVec_left [Fintype ι] [Fintype κ] (A : Matrix κ ι ℂ) (φ : Ket ι) (ψ : Ket κ) :
    braket (A *ᵥ φ) ψ = braket φ (Aᴴ *ᵥ ψ) := by
  rw [braket_eq_dotProduct, braket_eq_dotProduct, star_mulVec, dotProduct_mulVec]

theorem braket_mulVec_right [Fintype ι] [Fintype κ] (A : Matrix κ ι ℂ) (φ : Ket κ) (ψ : Ket ι) :
    braket φ (A *ᵥ ψ) = braket (Aᴴ *ᵥ φ) ψ := by rw [braket_mulVec_left, conjTranspose_conjTranspose]

theorem ketbra_def (φ : Ket κ) (ψ : Ket ι) : ketbra φ ψ = of fun k i => φ k * star (ψ i) := rfl

theorem ketbra_apply (φ : Ket κ) (ψ : Ket ι) (k : κ) (i : ι) : ketbra φ ψ k i = φ k * star (ψ i) := rfl

theorem ketbra_mulVec [Fintype ι] (φ : Ket κ) (ψ χ : Ket ι) : ketbra φ ψ *ᵥ χ = braket ψ χ • φ := by
  ext k
  simp only [mulVec, dotProduct, ketbra_apply, braket_def, Pi.smul_apply, smul_eq_mul, sum_mul]
  exact sum_congr rfl fun _ _ => by ring

@[simp] theorem conjTranspose_ketbra (φ : Ket κ) (ψ : Ket ι) : (ketbra φ ψ)ᴴ = ketbra ψ φ := by
  ext; simp [ketbra_apply, mul_comm]

theorem mul_ketbra [Fintype κ] (A : Matrix μ κ ℂ) (φ : Ket κ) (ψ : Ket ι) : A * ketbra φ ψ = ketbra (A *ᵥ φ) ψ := by
  ext; simp only [mul_apply, ketbra_apply, mulVec, dotProduct, sum_mul, mul_assoc]

theorem ketbra_mul [Fintype ι] (φ : Ket κ) (ψ : Ket ι) (A : Matrix ι μ ℂ) : ketbra φ ψ * A = ketbra φ (Aᴴ *ᵥ ψ) := by
  rw [← conjTranspose_conjTranspose (ketbra φ ψ * A), conjTranspose_mul, conjTranspose_ketbra, mul_ketbra,
    conjTranspose_ketbra]

theorem trace_ketbra [Fintype ι] (φ ψ : Ket ι) : (ketbra φ ψ).trace = braket ψ φ := sum_congr rfl fun _ _ => mul_comm _ _

theorem proj_mulVec [Fintype ι] [DecidableEq ι] (E : ι → Prop) (ψ : Ket ι) (i : ι) [Decidable (E i)] :
    (proj E *ᵥ ψ) i = if E i then ψ i else 0 := by
  by_cases h : E i <;> simp [proj, mulVec_diagonal, h]

theorem basisMap_apply [DecidableEq κ] (f : ι → κ) (k : κ) (i : ι) : basisMap f k i = if k = f i then 1 else 0 := rfl

theorem basisMap_mulVec_ket [Fintype ι] [DecidableEq ι] [DecidableEq κ] (f : ι → κ) (i : ι) :
    basisMap f *ᵥ ket i = ket (f i) := (mulVec_ket _ _).trans (ket_def _).symm

theorem basisMap_mulVec_image [Fintype ι] [DecidableEq κ] {f : ι → κ} (hf : f.Injective) (ψ : Ket ι) (i : ι) :
    (basisMap f *ᵥ ψ) (f i) = ψ i := by
  classical simp [mulVec, dotProduct, basisMap_apply, hf.eq_iff]

theorem basisMap_equiv_mulVec [Fintype ι] [DecidableEq κ] (e : ι ≃ κ) (ψ : Ket ι) : basisMap e *ᵥ ψ = ψ ∘ e.symm := by
  ext k; simpa using basisMap_mulVec_image e.injective ψ (e.symm k)

theorem mul_basisMap [Fintype κ] [DecidableEq κ] (A : Matrix μ κ ℂ) (f : ι → κ) : A * basisMap f = A.submatrix id f := by
  ext; simp [mul_apply, basisMap_apply]

theorem basisMap_mul_basisMap [Fintype κ] [DecidableEq κ] [DecidableEq μ] (g : κ → μ) (f : ι → κ) :
    basisMap g * basisMap f = basisMap (g ∘ f) := mul_basisMap _ _

@[simp] theorem basisMap_id [DecidableEq ι] : basisMap (id : ι → ι) = 1 := by ext; simp [basisMap_apply, one_apply]

theorem conjTranspose_basisMap [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) : (basisMap e)ᴴ = basisMap e.symm := by
  ext i k
  by_cases h : k = e i
  · simp [basisMap_apply, h]
  · simp [basisMap_apply, h, e.eq_symm_apply, Ne.symm h]

/-- Mathlib's permutation matrices act on rows, hence the inverse. -/
theorem basisMap_eq_permMatrix [DecidableEq ι] (π : Equiv.Perm ι) : basisMap π = π⁻¹.permMatrix ℂ := by
  ext k i; simp [basisMap_apply, PEquiv.toMatrix_apply, Equiv.symm_apply_eq]

/-- A controlled operator is block diagonal. Mathlib puts the index of the block second. -/
theorem controlled_eq_blockDiagonal [DecidableEq α] (U : α → Matrix κ ι ℂ) :
    controlled U = (blockDiagonal U).submatrix Prod.swap Prod.swap := rfl

theorem controlled_apply [DecidableEq α] (U : α → Matrix κ ι ℂ) (p : α × κ) (q : α × ι) :
    controlled U p q = if p.1 = q.1 then U p.1 p.2 q.2 else 0 := rfl

theorem controlled_mulVec [Fintype α] [DecidableEq α] [Fintype ι] (U : α → Matrix κ ι ℂ) (ψ : Ket (α × ι)) (p : α × κ) :
    (controlled U *ᵥ ψ) p = (U p.1 *ᵥ fun i => ψ (p.1, i)) p.2 := by
  simp only [mulVec, dotProduct, controlled_apply, Fintype.sum_prod_type]
  rw [sum_comm]; simp

theorem controlled_mul [Fintype α] [DecidableEq α] [Fintype κ] (U : α → Matrix μ κ ℂ) (V : α → Matrix κ ι ℂ) :
    controlled U * controlled V = controlled fun a => U a * V a := by
  ext p q
  refine (controlled_mulVec U (fun r => controlled V r q) p).trans ?_
  by_cases h : p.1 = q.1 <;> simp [controlled_apply, h, mulVec, dotProduct, mul_apply]

theorem conjTranspose_controlled [DecidableEq α] (U : α → Matrix κ ι ℂ) : (controlled U)ᴴ = controlled fun a => (U a)ᴴ := by
  ext p q
  by_cases h : p.1 = q.1
  · simp [controlled_apply, h]
  · simp [controlled_apply, h, Ne.symm h]

theorem controlled_const [DecidableEq α] (U : Matrix κ ι ℂ) : controlled (fun _ : α => U) = (1 : Op α) ⊗ₖ U := by
  ext p q; simp [controlled_apply, one_apply]

@[simp] theorem controlled_one [DecidableEq α] [DecidableEq ι] : controlled (fun _ : α => (1 : Op ι)) = 1 := by
  rw [controlled_const, one_kronecker_one]

theorem kronecker_mulVec_tensor [Fintype ι] [Fintype μ] (A : Matrix κ ι ℂ) (B : Matrix ν μ ℂ) (φ : Ket ι) (ψ : Ket μ) :
    A ⊗ₖ B *ᵥ tensor φ ψ = tensor (A *ᵥ φ) (B *ᵥ ψ) := by
  ext p
  simp only [mulVec, dotProduct, tensor_apply, Fintype.sum_prod_type, sum_mul_sum, kroneckerMap_apply]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem kronecker_one_mulVec [Fintype ι] [Fintype μ] [DecidableEq μ] (A : Matrix κ ι ℂ) (ψ : Ket (ι × μ)) (p : κ × μ) :
    (A ⊗ₖ (1 : Op μ) *ᵥ ψ) p = (A *ᵥ fun i => ψ (i, p.2)) p.1 := by
  simp [mulVec, dotProduct, Fintype.sum_prod_type, one_apply]

theorem one_kronecker_mulVec [Fintype ι] [Fintype μ] [DecidableEq μ] (A : Matrix κ ι ℂ) (ψ : Ket (μ × ι)) (p : μ × κ) :
    ((1 : Op μ) ⊗ₖ A *ᵥ ψ) p = (A *ᵥ fun i => ψ (p.1, i)) p.2 := by
  rw [← controlled_const, controlled_mulVec]

/-! ## Tensor products of families -/

section Families
variable [Fintype α] {ι κ μ : α → Type}

theorem tensorPi_apply (U : ∀ a, Matrix (κ a) (ι a) ℂ) (y x) : tensorPi U y x = ∏ a, U a (y a) (x a) := rfl

theorem conjTranspose_tensorPi (U : ∀ a, Matrix (κ a) (ι a) ℂ) : (tensorPi U)ᴴ = tensorPi fun a => (U a)ᴴ := by
  ext; simp [tensorPi_apply]

@[simp] theorem tensorPi_one [∀ a, DecidableEq (ι a)] : tensorPi (fun a => (1 : Op (ι a))) = 1 := by
  ext y x
  by_cases h : y = x
  · subst h; simp [tensorPi_apply]
  · obtain ⟨a, ha⟩ := Function.ne_iff.1 h
    rw [one_apply_ne h]
    exact prod_eq_zero (mem_univ a) (one_apply_ne ha)

theorem tensorPi_mul [DecidableEq α] [∀ a, Fintype (κ a)] (U : ∀ a, Matrix (μ a) (κ a) ℂ) (V : ∀ a, Matrix (κ a) (ι a) ℂ) :
    tensorPi U * tensorPi V = tensorPi fun a => U a * V a := by
  ext; simp only [mul_apply, tensorPi_apply, prod_univ_sum, Fintype.piFinset_univ, prod_mul_distrib]

/-- A product operator acts factor by factor on a product vector. -/
theorem tensorPi_mulVec_prod [DecidableEq α] [∀ a, Fintype (ι a)] (U : ∀ a, Matrix (κ a) (ι a) ℂ) (ψ : ∀ a, Ket (ι a)) :
    (tensorPi U *ᵥ fun x => ∏ a, ψ a (x a)) = fun y => ∏ a, (U a *ᵥ ψ a) (y a) := by
  ext; simp only [mulVec, dotProduct, tensorPi_apply, prod_univ_sum, Fintype.piFinset_univ, prod_mul_distrib]

theorem normSq_prod [DecidableEq α] [∀ a, Fintype (ι a)] (ψ : ∀ a, Ket (ι a)) :
    normSq (fun x : ∀ a, ι a => ∏ a, ψ a (x a)) = ∏ a, normSq (ψ a) := by
  simp only [normSq, prod_univ_sum, Fintype.piFinset_univ, norm_prod, prod_pow]

theorem isIsometry_tensorPi [DecidableEq α] [∀ a, Fintype (κ a)] [∀ a, DecidableEq (ι a)] {U : ∀ a, Matrix (κ a) (ι a) ℂ}
    (h : ∀ a, IsIsometry (U a)) : IsIsometry (tensorPi U) := by
  rw [IsIsometry, conjTranspose_tensorPi, tensorPi_mul, ← tensorPi_one]
  exact congrArg tensorPi (funext h)

end Families

/-! ## Isometries and unitaries -/

section Isometries
variable [Fintype κ] [DecidableEq ι] {V : Matrix κ ι ℂ}

theorem IsIsometry.conjTranspose_mul (h : IsIsometry V) : Vᴴ * V = 1 := h

theorem IsIsometry.mul [Fintype μ] [DecidableEq κ] {W : Matrix μ κ ℂ} (hW : IsIsometry W) (hV : IsIsometry V) :
    IsIsometry (W * V) := by
  rw [IsIsometry, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hW.conjTranspose_mul, Matrix.one_mul]
  exact hV

theorem IsIsometry.smul (h : IsIsometry V) {c : ℂ} (hc : ‖c‖ = 1) : IsIsometry (c • V) := by
  have : c * star c = 1 := by
    rw [Complex.star_def, Complex.mul_conj, ← Complex.sq_norm, hc]; simp
  rw [IsIsometry, conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, this, one_smul]
  exact h

theorem IsIsometry.neg (h : IsIsometry V) : IsIsometry (-V) := by simpa [IsIsometry] using h

theorem IsIsometry.kronecker [Fintype ν] [DecidableEq μ] {W : Matrix ν μ ℂ} (hV : IsIsometry V) (hW : IsIsometry W) :
    IsIsometry (V ⊗ₖ W) := by
  rw [IsIsometry, conjTranspose_kronecker, ← mul_kronecker_mul, hV.conjTranspose_mul, hW.conjTranspose_mul,
    one_kronecker_one]

theorem isIsometry_basisMap [DecidableEq κ] {f : ι → κ} (hf : f.Injective) : IsIsometry (basisMap f) := by
  rw [IsIsometry, mul_basisMap]
  ext i j
  by_cases h : i = j
  · subst h; simp [basisMap_apply]
  · simp [basisMap_apply, h, hf.eq_iff, Ne.symm h]

theorem isIsometry_controlled [Fintype α] [DecidableEq α] {U : α → Matrix κ ι ℂ} (h : ∀ a, IsIsometry (U a)) :
    IsIsometry (controlled U) := by
  rw [IsIsometry, conjTranspose_controlled, controlled_mul, ← controlled_one]
  exact congrArg controlled (funext h)

variable [Fintype ι]

theorem IsIsometry.braket_mulVec (h : IsIsometry V) (φ ψ : Ket ι) : braket (V *ᵥ φ) (V *ᵥ ψ) = braket φ ψ := by
  rw [braket_mulVec_left, mulVec_mulVec, h.conjTranspose_mul, one_mulVec]

theorem IsIsometry.normSq_mulVec (h : IsIsometry V) (ψ : Ket ι) : normSq (V *ᵥ ψ) = normSq ψ := by
  simp only [normSq_eq_re, h.braket_mulVec]

theorem IsIsometry.norm₂_mulVec (h : IsIsometry V) (ψ : Ket ι) : ‖V *ᵥ ψ‖₂ = ‖ψ‖₂ := by
  simp only [norm₂_eq_sqrt, h.normSq_mulVec]

theorem IsIsometry.isState_mulVec (h : IsIsometry V) {ψ : Ket ι} (hψ : IsState ψ) : IsState (V *ᵥ ψ) :=
  (h.normSq_mulVec ψ).trans hψ

/-- By polarization, an operator that preserves lengths is an isometry. -/
theorem isIsometry_of_normSq (h : ∀ ψ, normSq (V *ᵥ ψ) = normSq ψ) : IsIsometry V := by
  have re (φ ψ : Ket ι) : (braket (V *ᵥ φ) (V *ᵥ ψ)).re = (braket φ ψ).re := by
    have := h (φ + ψ)
    rw [mulVec_add, normSq_add, normSq_add, h, h] at this
    linarith
  have all (φ ψ : Ket ι) : braket (V *ᵥ φ) (V *ᵥ ψ) = braket φ ψ :=
    Complex.ext (re φ ψ) (by simpa [mulVec_smul, braket_smul_right] using re φ (Complex.I • ψ))
  refine ext_ket fun j => funext fun i => ?_
  have := all (ket i) (ket j)
  rwa [braket_mulVec_left, braket_ket_left, braket_ket_left, mulVec_mulVec, ← congrFun (one_mulVec (ket j)) i] at this

@[simp] theorem isUnitary_one : IsUnitary (1 : Op ι) := by simp [IsIsometry]

theorem isUnitary_iff_mem {U : Op ι} : IsUnitary U ↔ U ∈ unitaryGroup ι ℂ := mem_unitaryGroup_iff'.symm

theorem IsIsometry.mul_conjTranspose {U : Op ι} (h : IsIsometry U) : U * Uᴴ = 1 :=
  mem_unitaryGroup_iff.1 (isUnitary_iff_mem.1 h)

theorem IsIsometry.conjTranspose {U : Op ι} (h : IsIsometry U) : IsUnitary Uᴴ := by
  rw [IsUnitary, IsIsometry, conjTranspose_conjTranspose, h.mul_conjTranspose]

theorem IsIsometry.pow {U : Op ι} (h : IsIsometry U) : ∀ n : ℕ, IsUnitary (U ^ n)
  | 0 => by simp
  | n + 1 => by rw [pow_succ]; exact IsIsometry.mul (h.pow n) h

theorem isUnitary_diagonal {d : ι → ℂ} (h : ∀ i, ‖d i‖ = 1) : IsUnitary (diagonal d) :=
  isIsometry_of_normSq fun ψ => by simp [normSq, mulVec_diagonal, h]

end Isometries

/-! ## Projectors -/

variable [Fintype ι] [DecidableEq ι]

theorem proj_mul_proj (E F : ι → Prop) : proj E * proj F = proj fun i => E i ∧ F i := by
  simp only [proj, diagonal_mul_diagonal]
  exact congrArg diagonal (funext fun i => by by_cases hE : E i <;> by_cases hF : F i <;> simp [hE, hF])

omit [Fintype ι] in
@[simp] theorem conjTranspose_proj (E : ι → Prop) : (proj E)ᴴ = proj E := by
  rw [proj, diagonal_conjTranspose]
  exact congrArg diagonal (funext fun i => by by_cases hE : E i <;> simp [hE])

omit [Fintype ι] in
theorem proj_add_proj_not (E : ι → Prop) : proj E + proj (fun i => ¬E i) = 1 := by
  rw [proj, proj, diagonal_add, ← diagonal_one]
  exact congrArg diagonal (funext fun i => by by_cases hE : E i <;> simp [hE])

theorem isProjection_proj (E : ι → Prop) : IsStarProjection (proj E) :=
  ⟨by simp [IsIdempotentElem, proj_mul_proj], conjTranspose_proj E⟩

theorem proj_mulVec_add_not (E : ι → Prop) (ψ : Ket ι) : proj E *ᵥ ψ + proj (fun i => ¬E i) *ᵥ ψ = ψ := by
  rw [← add_mulVec, proj_add_proj_not, one_mulVec]

theorem outcomeProb_eq_normSq (ψ : Ket ι) (E : ι → Prop) : outcomeProb ψ E = normSq (proj E *ᵥ ψ) := by
  classical exact sum_congr rfl fun i _ => by by_cases hE : E i <;> simp [proj_mulVec, hE]

theorem sqrt_outcomeProb (ψ : Ket ι) (E : ι → Prop) : √(outcomeProb ψ E) = ‖proj E *ᵥ ψ‖₂ := by
  rw [outcomeProb_eq_normSq, norm₂_eq_sqrt]

theorem norm₂_proj_mulVec_le (E : ι → Prop) (ψ : Ket ι) : ‖proj E *ᵥ ψ‖₂ ≤ ‖ψ‖₂ :=
  norm₂_le_norm₂.2 ((outcomeProb_eq_normSq ψ E).ge.trans (outcomeProb_le_normSq ψ E))

omit [DecidableEq ι] in
theorem normSq_projection_mulVec {P : Op ι} (h : IsStarProjection P) (ψ : Ket ι) : normSq (P *ᵥ ψ) = (braket ψ (P *ᵥ ψ)).re := by
  rw [normSq_eq_re, braket_mulVec_left, mulVec_mulVec, ← star_eq_conjTranspose, h.isSelfAdjoint.star_eq,
    h.isIdempotentElem.eq]

omit [DecidableEq ι] in
/-- A projector splits a vector into two orthogonal parts. -/
theorem normSq_projection_add {P : Op ι} (h : IsStarProjection P) (ψ : Ket ι) :
    normSq (P *ᵥ ψ) + normSq (ψ - P *ᵥ ψ) = normSq ψ := by
  rw [normSq_sub, ← normSq_projection_mulVec h]; ring

omit [DecidableEq ι] in
theorem norm₂_projection_mulVec_le {P : Op ι} (h : IsStarProjection P) (ψ : Ket ι) : ‖P *ᵥ ψ‖₂ ≤ ‖ψ‖₂ :=
  norm₂_le_norm₂.2 ((le_add_of_nonneg_right (normSq_nonneg _)).trans (normSq_projection_add h ψ).le)

/-! ## Close vectors give close probabilities -/

theorem abs_sqrt_outcomeProb_sub_le (φ ψ : Ket ι) (E : ι → Prop) :
    |√(outcomeProb φ E) - √(outcomeProb ψ E)| ≤ ‖φ - ψ‖₂ := by
  rw [sqrt_outcomeProb, sqrt_outcomeProb]
  exact (abs_norm₂_sub_le _ _).trans (mulVec_sub (proj E) φ ψ ▸ norm₂_proj_mulVec_le E (φ - ψ))

/-- For states, the probabilities of an event differ by at most the Euclidean distance. -/
theorem abs_outcomeProb_sub_le {φ ψ : Ket ι} (hφ : IsState φ) (hψ : IsState ψ) (E : ι → Prop) :
    |outcomeProb φ E - outcomeProb ψ E| ≤ ‖φ - ψ‖₂ := by
  -- Only the lengths of the parts inside and outside `E` matter, so this is a fact about two unit vectors in the plane.
  have plane (a b c d : ℝ) (h₁ : a ^ 2 + b ^ 2 = 1) (h₂ : c ^ 2 + d ^ 2 = 1) :
      (a ^ 2 - c ^ 2) ^ 2 ≤ (a - c) ^ 2 + (b - d) ^ 2 := by
    have e : a ^ 2 - c ^ 2 = (a * d - b * c) * (a * d + b * c) := by linear_combination c ^ 2 * h₁ - a ^ 2 * h₂
    have one : (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) = 1 := by rw [h₁, h₂, one_mul]
    have plus : (a * d + b * c) ^ 2 ≤ 1 := by linarith [sq_nonneg (a * c - b * d)]
    have minus : (a * d - b * c) ^ 2 ≤ (a - c) ^ 2 + (b - d) ^ 2 := by linarith [sq_nonneg (a * c + b * d - 1)]
    rw [e, mul_pow]
    exact (mul_le_of_le_one_right (sq_nonneg _) plus).trans minus
  have sq (χ : Ket ι) (F : ι → Prop) : √(outcomeProb χ F) ^ 2 = outcomeProb χ F := Real.sq_sqrt (outcomeProb_nonneg χ F)
  have part (F : ι → Prop) : (√(outcomeProb φ F) - √(outcomeProb ψ F)) ^ 2 ≤ outcomeProb (φ - ψ) F := by
    rw [← sq (φ - ψ), ← sq_abs, sqrt_outcomeProb, sqrt_outcomeProb, sqrt_outcomeProb, mulVec_sub]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm₂_sub_le _ _) 2
  have := plane √(outcomeProb φ E) √(outcomeProb φ fun i => ¬E i) √(outcomeProb ψ E) √(outcomeProb ψ fun i => ¬E i)
    (by rw [sq, sq, outcomeProb_add_not]; exact hφ) (by rw [sq, sq, outcomeProb_add_not]; exact hψ)
  rw [sq, sq] at this
  rw [norm₂_eq_sqrt]
  exact Real.abs_le_sqrt ((this.trans (add_le_add (part _) (part _))).trans (outcomeProb_add_not _ E).le)

/-! ## Sequences of operators -/

@[simp] theorem evolve_zero (U : ℕ → Op ι) : evolve U 0 = 1 := rfl

theorem evolve_succ (U : ℕ → Op ι) (t : ℕ) : evolve U (t + 1) = U t * evolve U t := rfl

theorem evolve_succ_mulVec (U : ℕ → Op ι) (t : ℕ) (ψ : Ket ι) : evolve U (t + 1) *ᵥ ψ = U t *ᵥ evolve U t *ᵥ ψ :=
  (mulVec_mulVec _ _ _).symm

theorem evolve_congr {U V : ℕ → Op ι} : ∀ {t : ℕ}, (∀ s < t, U s = V s) → evolve U t = evolve V t
  | 0, _ => rfl
  | t + 1, h => by rw [evolve_succ, evolve_succ, h t t.lt_succ_self, evolve_congr fun s hs => h s (Nat.lt_succ_of_lt hs)]

theorem evolve_add (U : ℕ → Op ι) (s : ℕ) : ∀ t, evolve U (s + t) = evolve (fun r => U (s + r)) t * evolve U s
  | 0 => (Matrix.one_mul _).symm
  | t + 1 => by rw [← add_assoc, evolve_succ, evolve_succ, evolve_add U s t, Matrix.mul_assoc]

theorem evolve_const (U : Op ι) : ∀ t, evolve (fun _ => U) t = U ^ t
  | 0 => by simp
  | t + 1 => by rw [evolve_succ, evolve_const U t, pow_succ']

theorem isUnitary_evolve {U : ℕ → Op ι} (h : ∀ t, IsUnitary (U t)) : ∀ t, IsUnitary (evolve U t)
  | 0 => isUnitary_one
  | t + 1 => IsIsometry.mul (h t) (isUnitary_evolve h t)

/-- Errors add up. If each `V s` is a contraction, then any sequence `φ` stays as close to the run of `V` as the sum of the
errors of its single steps. -/
theorem norm₂_sub_evolve_le {V : ℕ → Op ι} (hV : ∀ s χ, ‖V s *ᵥ χ‖₂ ≤ ‖χ‖₂) (φ : ℕ → Ket ι) :
    ∀ t, ‖φ t - evolve V t *ᵥ φ 0‖₂ ≤ ∑ s ∈ range t, ‖φ (s + 1) - V s *ᵥ φ s‖₂
  | 0 => by simp
  | t + 1 => by
    rw [sum_range_succ, add_comm (∑ _ ∈ _, _), evolve_succ_mulVec]
    refine (norm₂_triangle _ (V t *ᵥ φ t) _).trans (add_le_add le_rfl ?_)
    rw [← mulVec_sub]
    exact (hV _ _).trans (norm₂_sub_evolve_le hV φ t)

/-- The hybrid argument: two runs differ by at most the sum of the differences of their steps, each measured on the state of
the first run. -/
theorem hybrid (U : ℕ → Op ι) {V : ℕ → Op ι} (hV : ∀ s, IsUnitary (V s)) (ψ : Ket ι) (t : ℕ) :
    ‖evolve U t *ᵥ ψ - evolve V t *ᵥ ψ‖₂ ≤ ∑ s ∈ range t, ‖(U s - V s) *ᵥ evolve U s *ᵥ ψ‖₂ := by
  simpa only [evolve_zero, one_mulVec, evolve_succ_mulVec, sub_mulVec] using
    norm₂_sub_evolve_le (fun s χ => ((hV s).norm₂_mulVec χ).le) (fun s => evolve U s *ᵥ ψ) t

end Shared.Quantum
