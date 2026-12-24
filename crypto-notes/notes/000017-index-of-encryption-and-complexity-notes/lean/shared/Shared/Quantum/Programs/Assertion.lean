import Shared.Quantum.Programs.Register
import Shared.Quantum.Operators

/-! # Assertions about a register

An assertion is a subspace, given by its projector. The ones in use say that a register holds a given state (`state`) or a
given value (`value`), that it holds only values from a given set (`among`), or that its parts satisfy given assertions
(`⊠` and `all`). -/

noncomputable section
namespace Shared.Quantum
open Matrix
open scoped Kronecker
variable {α β ι : Type} [Register α] [Register β] [Fintype ι] [DecidableEq ι]

/-- The product of the states `φ i`. -/
def product {α : Type} (φ : ι → Ket α) : Ket (ι → α) := fun x => ∏ i, φ i (x i)

theorem normSq_product (φ : ι → Ket α) : normSq (product φ) = ∏ i, normSq (φ i) := normSq_prod φ

theorem braket_product (φ ψ : ι → Ket α) : braket (product φ) (product ψ) = ∏ i, braket (φ i) (ψ i) := by
  simp only [braket_def, product, Finset.prod_univ_sum, Fintype.piFinset_univ, star_prod, Finset.prod_mul_distrib]

theorem isState_product {φ : ι → Ket α} (h : ∀ i, IsState (φ i)) : IsState (product φ) :=
  (normSq_product φ).trans (Finset.prod_eq_one fun i _ => h i)

/-- A subspace of the states of a register. -/
@[ext] structure Assertion (α : Type) [Register α] : Type where
  op : Op α
  isProjection : IsStarProjection op

namespace Assertion

/-- The vector lies in the subspace. -/
def Holds (P : Assertion α) (ψ : Ket α) : Prop := P.op *ᵥ ψ = ψ

instance : LE (Assertion α) := ⟨fun P Q => Q.op * P.op = P.op⟩

/-- The register holds the state `φ`. -/
def state (φ : Ket α) : Assertion α where
  op := ((normSq φ : ℂ))⁻¹ • ketbra φ φ
  isProjection := .of_isHermitian (by simp [IsHermitian]) <| by
    by_cases h : (normSq φ : ℂ) = 0
    · simp [h]
    · ext a b
      simp only [Matrix.smul_mul, Matrix.mul_smul, mul_ketbra, smul_mulVec, ketbra_mulVec, braket_self, Matrix.smul_apply,
        ketbra_apply, Pi.smul_apply, smul_eq_mul]
      field_simp

/-- The register holds only values in `E`. -/
def among (E : α → Prop) : Assertion α := ⟨proj E, isProjection_proj E⟩

/-- The register holds the value `a`. -/
def value (a : α) : Assertion α := among (· = a)

/-- Nothing is known of the register. -/
def anything : Assertion α := ⟨1, .one _⟩

/-- The orthogonal complement. -/
def not (P : Assertion α) : Assertion α := ⟨1 - P.op, P.isProjection.one_sub⟩

/-- The first register satisfies `P` and the second `Q`. -/
def and (P : Assertion α) (Q : Assertion β) : Assertion (α × β) :=
  ⟨P.op ⊗ₖ Q.op, .of_isHermitian
    (by simp [IsHermitian, conjTranspose_kronecker, P.isProjection.isHermitian.eq, Q.isProjection.isHermitian.eq])
    (by rw [← mul_kronecker_mul, P.isProjection.mul_self, Q.isProjection.mul_self])⟩

@[inherit_doc] scoped infixr:70 " ⊠ " => Assertion.and

/-- Each register `i` of an array satisfies `P i`. -/
def all (P : ι → Assertion α) : Assertion (ι → α) :=
  ⟨tensorPi fun i => (P i).op, .of_isHermitian
    (by simp [IsHermitian, conjTranspose_tensorPi, fun i => (P i).isProjection.isHermitian.eq])
    (by rw [tensorPi_mul]; simp [fun i => (P i).isProjection.mul_self])⟩

variable {P P' : Assertion α} {Q Q' : Assertion β} {φ ψ : Ket α} {E F : α → Prop}

theorem holds_op (P : Assertion α) (ψ : Ket α) : P.Holds (P.op *ᵥ ψ) := by
  rw [Holds, mulVec_mulVec, P.isProjection.mul_self]

theorem le_iff : P ≤ P' ↔ ∀ ψ, P.Holds ψ → P'.Holds ψ :=
  ⟨fun h ψ hψ => by rw [Holds, ← hψ, mulVec_mulVec, show P'.op * P.op = P.op from h],
    fun h => ext_ket fun a => by rw [← mulVec_mulVec]; exact h _ (P.holds_op _)⟩

instance : Preorder (Assertion α) where
  le_refl P := P.isProjection.mul_self
  le_trans _ _ _ h h' := le_iff.2 fun ψ hψ => le_iff.1 h' ψ (le_iff.1 h ψ hψ)

theorem le_anything (P : Assertion α) : P ≤ anything := Matrix.one_mul _

theorem and_mono (h : P ≤ P') (h' : Q ≤ Q') : P ⊠ Q ≤ P' ⊠ Q' :=
  (mul_kronecker_mul _ _ _ _).symm.trans (congrArg₂ (· ⊗ₖ ·) h h')

theorem all_mono {P Q : ι → Assertion α} (h : ∀ i, P i ≤ Q i) : all P ≤ all Q :=
  (tensorPi_mul _ _).trans (congrArg tensorPi (funext h))

theorem Holds.smul (h : P.Holds ψ) (z : ℂ) : P.Holds (z • ψ) := by rw [Holds, mulVec_smul, h]

theorem Holds.and {χ : Ket β} (h : P.Holds ψ) (h' : Q.Holds χ) : (P ⊠ Q).Holds (tensor ψ χ) :=
  (kronecker_mulVec_tensor _ _ _ _).trans (congrArg₂ tensor h h')

theorem holds_state_self (φ : Ket α) : (state φ).Holds φ := by
  by_cases h : normSq φ = 0
  · simp [Holds, normSq_eq_zero.1 h]
  · simp only [Holds, state, smul_mulVec, ketbra_mulVec, braket_self, smul_smul]
    rw [inv_mul_cancel₀ (by exact_mod_cast h), one_smul]

theorem holds_state : (state φ).Holds ψ ↔ ∃ z : ℂ, ψ = z • φ :=
  ⟨fun h => ⟨_, by simpa only [state, smul_mulVec, ketbra_mulVec, smul_smul] using Eq.symm h⟩,
    by rintro ⟨z, rfl⟩; exact (holds_state_self φ).smul z⟩

theorem state_le (h : P.Holds φ) : state φ ≤ P :=
  le_iff.2 fun ψ hψ => by obtain ⟨z, rfl⟩ := holds_state.1 hψ; exact h.smul z

theorem holds_among : (among E).Holds ψ ↔ ∀ a, ¬E a → ψ a = 0 := by
  classical
  simp only [Holds, among, funext_iff, proj_mulVec]
  exact forall_congr' fun a => by by_cases h : E a <;> simp [h, eq_comm]

theorem among_mono (h : ∀ a, E a → F a) : among E ≤ among F :=
  le_iff.2 fun _ hψ => holds_among.2 fun a ha => holds_among.1 hψ a (mt (h a) ha)

theorem among_apply (E : α → Prop) (a b : α) [Decidable (a = b ∧ E a)] : (among E).op a b = if a = b ∧ E a then 1 else 0 := by
  by_cases h : a = b <;> by_cases h' : E a <;> simp_all [among, proj]

theorem state_ket (a : α) : state (ket a) = value a := by
  ext x y
  rw [value, among_apply]
  by_cases h : x = a <;> by_cases h' : y = a <;> simp [state, ketbra_apply, ket_apply, h, h', eq_comm (a := a)]

theorem state_tensor (φ : Ket α) (χ : Ket β) : state (tensor φ χ) = state φ ⊠ state χ := by
  ext x y
  simp only [state, Assertion.and, normSq_tensor, Matrix.smul_apply, ketbra_apply, kroneckerMap_apply, tensor_apply,
    smul_eq_mul, star_mul, Complex.ofReal_mul, mul_inv]
  ring

theorem state_product (φ : ι → Ket α) : state (product φ) = all fun i => state (φ i) := by
  ext x y
  simp only [state, all, normSq_product]
  simp [ketbra_apply, tensorPi_apply, product, Finset.prod_mul_distrib]

theorem among_and (E : α → Prop) (F : β → Prop) : among E ⊠ among F = among fun x => E x.1 ∧ F x.2 := by
  classical
  ext x y
  simp only [Assertion.and, kroneckerMap_apply, among_apply, Prod.ext_iff]
  split_ifs <;> first | (exfalso; tauto) | simp

theorem all_among (E : ι → α → Prop) : all (fun i => among (E i)) = among fun x => ∀ i, E i (x i) := by
  classical
  ext x y
  simp only [all, tensorPi_apply, among_apply]
  split_ifs with h
  · exact Finset.prod_eq_one fun i _ => ite_eq_left ⟨congrFun h.1 i, h.2 i⟩
  · rw [funext_iff, ← forall_and, not_forall] at h
    obtain ⟨i, hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

theorem not_among (E : α → Prop) : (among E).not = among fun a => ¬E a :=
  Assertion.ext (eq_sub_of_add_eq' (proj_add_proj_not E)).symm

theorem among_true : among (fun _ : α => True) = anything := by
  ext x y; simp [among_apply, anything, one_apply]

theorem value_pair (a : α) (b : β) : value (a, b) = value a ⊠ value b := by
  simp only [value, among_and, Prod.ext_iff]

theorem all_value (x : ι → α) : all (fun i => value (x i)) = value x := by
  simp only [value, all_among, funext_iff]

theorem Holds.exists_tensor {χ : Ket (β × α)} (h : (Q ⊠ state φ).Holds χ) : ∃ χ' : Ket β, χ = tensor χ' φ :=
  ⟨fun b => ∑ y, Q.op b y.1 * (normSq φ : ℂ)⁻¹ * star (φ y.2) * χ y, (Eq.symm h).trans <| funext fun x => by
    simp only [tensor_apply, Finset.sum_mul, mulVec, dotProduct, Assertion.and, state, kroneckerMap_apply, Matrix.smul_apply,
      ketbra_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring⟩

theorem _root_.Shared.Quantum.product_ket (x : ι → α) : product (fun i => ket (x i)) = ket x := funext fun y => by
  by_cases h : y = x
  · simp [product, h]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    rw [ket_of_ne h]
    exact Finset.prod_eq_zero (f := fun i => ket (x i) (y i)) (Finset.mem_univ i) (ket_of_ne hi)

theorem Holds.exists_tensor' {χ : Ket (α × β)} (h : (state φ ⊠ Q).Holds χ) : ∃ χ' : Ket β, χ = tensor φ χ' :=
  ⟨fun b => ∑ y, Q.op b y.2 * (normSq φ : ℂ)⁻¹ * star (φ y.1) * χ y, (Eq.symm h).trans <| funext fun x => by
    simp only [tensor_apply, Finset.mul_sum, mulVec, dotProduct, Assertion.and, state, kroneckerMap_apply, Matrix.smul_apply,
      ketbra_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring⟩

theorem state_mul_state (h : braket φ ψ = 0) : (state φ).op * (state ψ).op = 0 := by
  ext; simp [state, mul_ketbra, smul_mulVec, ketbra_mulVec, h, ketbra_apply]

end Assertion
end Shared.Quantum
