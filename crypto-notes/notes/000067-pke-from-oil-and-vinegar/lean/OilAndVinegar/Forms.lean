import OilAndVinegar.Background.Uniform
import OilAndVinegar.Definitions.Construction
import Shared.LinearAlgebra.Forms

/-!
# Bilinear forms

The forms of either type are exactly the matrices `L + σ Lᵀ`, and those that vanish on a subspace form a group.
-/

noncomputable section
namespace OilAndVinegar
open Matrix Module

variable {F S S' : Type} [Field F] {o n K : ℕ} {type : FormType}

theorem isForm_alternating_iff {M : Matrix (Fin n) (Fin n) F} : IsForm .alternating M ↔ ∀ x, x ⬝ᵥ M *ᵥ x = 0 :=
  isAlt_iff_toBilin'.symm.trans isAlt_iff

theorem isForm_symmetric_iff {M : Matrix (Fin n) (Fin n) F} : IsForm .symmetric M ↔ Mᵀ = M := isSymm_toBilin'_iff_isSymm

/-! ## The matrices `L + σ Lᵀ` -/

theorem FormType.sign_mul_self (type : FormType) : (type.sign : F) * type.sign = 1 := by
  cases type <;> simp [FormType.sign]

@[simp] theorem bar_zero (σ : F) : bar σ (0 : Matrix S S F) = 0 := by simp [bar]

theorem bar_add (σ : F) (L L' : Matrix S S F) : bar σ (L + L') = bar σ L + bar σ L' := by
  simp only [bar, transpose_add, smul_add]
  abel

theorem bar_sub (σ : F) (L L' : Matrix S S F) : bar σ (L - L') = bar σ L - bar σ L' :=
  eq_sub_of_add_eq (by rw [← bar_add, sub_add_cancel])

theorem bar_conj [Fintype S] (σ : F) (J : Matrix S S' F) (L : Matrix S S F) : bar σ (Jᵀ * L * J) = Jᵀ * bar σ L * J := by
  simp [bar, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]

/-- The values of the form `L + σ Lᵀ`. -/
theorem dotProduct_bar_mulVec [Fintype S] (σ : F) (L : Matrix S S F) (x y : S → F) :
    x ⬝ᵥ bar σ L *ᵥ y = x ⬝ᵥ L *ᵥ y + σ * (y ⬝ᵥ L *ᵥ x) := by
  rw [bar, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_transpose_mulVec]

/-- The upper triangle of an alternating matrix, or half of a symmetric one. -/
def FormType.half : FormType → Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F
  | .alternating, M => of fun i j => if i < j then M i j else 0
  | .symmetric, M => (2 : F)⁻¹ • M

theorem isForm_bar (type : FormType) (L : Matrix (Fin n) (Fin n) F) : IsForm type (bar type.sign L) := by
  cases type
  · simp [isForm_alternating_iff, dotProduct_bar_mulVec, FormType.sign]
  · simp [isForm_symmetric_iff, bar, FormType.sign, add_comm]

theorem two_eq_zero_iff_even_card [Fintype F] : (2 : F) = 0 ↔ Even (Fintype.card F) := by
  rw [Nat.even_iff, ← FiniteField.even_card_iff_char_two]
  exact ⟨fun h => by_contra fun ne => Ring.two_ne_zero ne h, fun h => by
    exact_mod_cast (ringChar.spec F 2).2 (h ▸ dvd_rfl)⟩

theorem bar_half [Fintype F] (allowed : type.AllowedOver F) {M : Matrix (Fin n) (Fin n) F} (h : IsForm type M) :
    bar type.sign (type.half M) = M := by
  cases type
  · have alt : M.IsAlt := isAlt_iff_toBilin'.2 h
    ext i j
    rcases lt_trichotomy i j with lt | rfl | gt
    · simp [bar, FormType.half, lt, lt.not_gt]
    · simp [bar, FormType.half, alt.diag]
    · simp [bar, FormType.half, FormType.sign, gt, gt.not_gt, alt.skew i j]
  · have two : (2 : F) ≠ 0 := mt two_eq_zero_iff_even_card.1 (Nat.not_even_iff_odd.2 (allowed rfl))
    simp only [bar, FormType.half, FormType.sign, one_smul, transpose_smul, isForm_symmetric_iff.1 h]
    rw [← add_smul, ← two_mul, mul_inv_cancel₀ two, one_smul]

/-! ## Forms that vanish on a subspace -/

/-- It is enough to check vanishing on a spanning set. -/
theorem vanishesOn_span_iff {I : Type} {M : Matrix (Fin n) (Fin n) F} {B : I → Fin n → F} :
    VanishesOn M (Submodule.span F (Set.range B)) ↔ ∀ i j, B i ⬝ᵥ M *ᵥ B j = 0 := by
  refine ⟨fun h i j => h _ (Submodule.subset_span ⟨i, rfl⟩) _ (Submodule.subset_span ⟨j, rfl⟩), fun h x hx y hy => ?_⟩
  induction hx, hy using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, rfl⟩ := hy
    exact h i j
  | _ => simp_all [mulVec_add, mulVec_smul]

/-- The lists of `K` forms that vanish on `O`. -/
def vanishingForms (type : FormType) (K : ℕ) (O : Submodule F (Fin n → F)) :
    AddSubgroup (Fin K → Matrix (Fin n) (Fin n) F) where
  carrier := {M | ∀ u, IsForm type (M u) ∧ VanishesOn (M u) O}
  zero_mem' := by cases type <;> simp [isForm_alternating_iff, isForm_symmetric_iff, VanishesOn]
  add_mem' := by cases type <;> simp +contextual [isForm_alternating_iff, isForm_symmetric_iff, VanishesOn, add_mulVec]
  neg_mem' := by cases type <;> simp +contextual [isForm_alternating_iff, isForm_symmetric_iff, VanishesOn, neg_mulVec]

variable [Fintype F]

theorem randomForms_eq :
    randomForms F type o n K = (randomSubspace F o n).bind fun O => unifIn (vanishingForms type K O) := rfl

theorem pr_finrank_eq_pos (h : o ≤ n) : 0 < (unif (Submodule F (Fin n → F))).pr fun O => finrank F O = o := by
  obtain ⟨O, -, -, dimension⟩ := Submodule.exists_between_finrank_eq (bot_le (a := (⊤ : Submodule F (Fin n → F))))
    (d := o) (by simp) (by simpa using h)
  exact pr_unif_pos ⟨O, dimension⟩

theorem mem_support_randomSubspace (h : o ≤ n) {O : Submodule F (Fin n → F)} :
    O ∈ (randomSubspace F o n).support ↔ finrank F O = o := by
  simp [randomSubspace, Law.mem_support_cond (pr_finrank_eq_pos (F := F) h)]

theorem oilDimension_le {r : ℝ} (hr : 1 ≤ r) (n : ℕ) : oilDimension r n ≤ n :=
  Nat.floor_le_of_le (div_le_self n.cast_nonneg hr)

end OilAndVinegar
