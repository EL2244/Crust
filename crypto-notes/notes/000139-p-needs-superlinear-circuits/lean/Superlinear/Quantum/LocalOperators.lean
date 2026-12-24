import Shared.Quantum.Circuits.Wires
import Shared.LinearAlgebra.OperatorNorm
import Shared.Complexity.Circuit.Boolean

/-! # Products of local operators (Section 20.2)

A local operator acts on a few qubits, has norm at most one, and may depend on one bit of the input. A product of `m` of
them lives on O(m) qubits, however large the register is. The paper also lets a local operator add or remove qubits.
Ours need not, because the register is fixed. -/

noncomputable section
namespace Superlinear.Quantum
open Complexity Shared.Quantum Matrix Function

variable {α β : Type} [Bits α] [Bits β] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {k m n : ℕ}

/-- `T x` applies a matrix of norm at most one to a fixed set of at most `k` qubits. One bit of `x` may choose the
matrix. -/
def IsLocal (k : ℕ) (T : α → Op (ι → Bool)) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (w : κ ↪ ι) (control : α → F2) (M : F2 → Op (κ → Bool)),
    Fintype.card κ ≤ k ∧ IsProj control ∧ (∀ b, (M b).opNorm ≤ 1) ∧ ∀ x, T x = onWires w (M (control x))

/-- `T` is a product of `m` local operators. -/
inductive IsLocalProduct (k : ℕ) : (α → Op (ι → Bool)) → ℕ → Prop
  | one : IsLocalProduct k (fun _ => 1) 0
  | step {F T : α → Op (ι → Bool)} {m : ℕ} :
    IsLocal k F → IsLocalProduct k T m → IsLocalProduct k (fun x => F x * T x) (m + 1)

variable {F T : α → Op (ι → Bool)}

theorem IsLocal.product (h : IsLocal k F) : IsLocalProduct k F 1 := by
  simpa only [Matrix.mul_one] using IsLocalProduct.step h .one

theorem IsLocalProduct.mul (hF : IsLocalProduct k F m) (hT : IsLocalProduct k T n) :
    IsLocalProduct k (fun x => F x * T x) (n + m) := by
  induction hF with
  | one => simp only [Matrix.one_mul]; exact hT
  | step first _ ih => simp only [Matrix.mul_assoc]; exact .step first ih

theorem IsLocalProduct.prod_ofFn {q : ℕ} {T : Fin q → α → Op (ι → Bool)} (h : ∀ i, IsLocalProduct k (T i) m) :
    IsLocalProduct k (fun x => (List.ofFn fun i => T i x).prod) (q * m) := by
  induction q with
  | zero => simp only [List.ofFn_zero, List.prod_nil, Nat.zero_mul]; exact .one
  | succ q ih => simp only [List.ofFn_succ, List.prod_cons, Nat.succ_mul]; exact (h 0).mul (ih fun i => h i.succ)

theorem IsLocalProduct.adjoint (h : IsLocalProduct k T m) : IsLocalProduct k (fun x => (T x)ᴴ) m := by
  induction h with
  | one => simp only [conjTranspose_one]; exact .one
  | @step F T m first _ ih =>
    obtain ⟨κ, _, _, w, control, M, small, isBit, norm, hF⟩ := first
    have last : IsLocal k fun x => (F x)ᴴ :=
      ⟨κ, inferInstance, inferInstance, w, control, fun b => (M b)ᴴ, small, isBit,
        fun b => (opNorm_conjTranspose _).trans_le (norm b), fun x => by simp only [hF, conjTranspose_onWires]⟩
    simp only [conjTranspose_mul, Nat.add_comm m]
    exact ih.mul last.product

theorem IsLocalProduct.comp_proj (h : IsLocalProduct k T m) {g : β → α} (hg : IsProj g) :
    IsLocalProduct k (fun x => T (g x)) m := by
  induction h with
  | one => exact .one
  | step first _ ih =>
    obtain ⟨κ, _, _, w, control, M, small, isBit, norm, hF⟩ := first
    exact .step ⟨κ, inferInstance, inferInstance, w, _, M, small, isBit.comp hg, norm, fun x => hF (g x)⟩ ih

theorem IsLocalProduct.embed (h : IsLocalProduct k T m) (v : ι ↪ κ) :
    IsLocalProduct k (fun x => onWires v (T x)) m := by
  induction h with
  | one => simp only [onWires_one]; exact .one
  | step first _ ih =>
    obtain ⟨μ, _, _, w, control, M, small, isBit, norm, hF⟩ := first
    simp only [onWires_mul]
    exact .step ⟨μ, inferInstance, inferInstance, w.trans v, control, M, small, isBit, norm,
      fun x => by simp only [hF, onWires_onWires]⟩ ih

/-- A product of `m` local operators is such a product on any set of qubits that contains the at most `k * m` that it
uses. -/
theorem IsLocalProduct.exists_used (h : IsLocalProduct k T m) :
    ∃ used : Finset ι, used.card ≤ k * m ∧ ∀ S : Finset ι, used ⊆ S →
      ∃ T' : α → Op (S → Bool), IsLocalProduct k T' m ∧ ∀ x, T x = onWires (Embedding.subtype (· ∈ S)) (T' x) := by
  induction h with
  | one => exact ⟨∅, le_rfl, fun S _ => ⟨_, .one, fun _ => (onWires_one _).symm⟩⟩
  | @step F T m first _ ih =>
    obtain ⟨κ, _, _, w, control, M, small, isBit, norm, hF⟩ := first
    obtain ⟨used, few, restrict⟩ := ih
    refine ⟨used ∪ Finset.univ.map w, (Finset.card_union_le _ _).trans ?_, fun S hS => ?_⟩
    · rw [Finset.card_map, Finset.card_univ, Nat.mul_succ]
      omega
    · obtain ⟨T', product, hT⟩ := restrict S fun i hi => hS (Finset.mem_union_left _ hi)
      let w' : κ ↪ S := ⟨fun i => ⟨w i, hS (by simp)⟩, fun i j e => w.injective (congrArg Subtype.val e)⟩
      refine ⟨fun x => onWires w' (M (control x)) * T' x,
        .step ⟨κ, inferInstance, inferInstance, w', control, M, small, isBit, norm, fun _ => rfl⟩ product, fun x => ?_⟩
      simp only [onWires_mul, onWires_onWires, hF, hT]
      rfl

/-! ## Unused qubits do not matter -/

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem onWires_injective (w : κ ↪ ι) : Injective (onWires w) := fun U V same => by
  ext a b
  have agree (i : ι) (hi : i ∉ Set.range w) : overwrite w a (fun _ => false) i = overwrite w b (fun _ => false) i := by
    simp only [overwrite_of_notMem _ _ _ hi]
  have entry := congrFun (congrFun same (overwrite w a fun _ => false)) (overwrite w b fun _ => false)
  simpa only [onWires_of_agree w _ agree, overwrite_comp] using entry

/-- Tensoring with the identity on the other qubits is a homomorphism of C⋆-algebras. -/
def onWiresHom (w : κ ↪ ι) : Op (κ → Bool) →⋆ₙₐ[ℂ] Op (ι → Bool) where
  toFun := onWires w
  map_zero' := by simpa using onWires_smul w 0 0
  map_add' := onWires_add w
  map_smul' c U := onWires_smul w U c
  map_mul' U V := onWires_mul w U V
  map_star' U := (conjTranspose_onWires w U).symm

theorem onWires_sum {Ω : Type} (w : κ ↪ ι) (S : Finset Ω) (U : Ω → Op (κ → Bool)) :
    onWires w (∑ ω ∈ S, U ω) = ∑ ω ∈ S, onWires w (U ω) :=
  map_sum (onWiresHom w) U S

open scoped Matrix.Norms.L2Operator in
theorem opNorm_onWires_le (w : κ ↪ ι) (M : Op (κ → Bool)) : (onWires w M).opNorm ≤ M.opNorm := by
  rw [opNorm_eq_norm, opNorm_eq_norm]
  exact NonUnitalStarAlgHom.norm_apply_le (onWiresHom w) M

end Superlinear.Quantum
