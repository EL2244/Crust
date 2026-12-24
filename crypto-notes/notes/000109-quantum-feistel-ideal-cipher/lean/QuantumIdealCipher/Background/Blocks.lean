import QuantumIdealCipher.Background.Renaming
import QuantumIdealCipher.Definitions.Indifferentiability

/-! # Blocks of a unitary, and the two interfaces of a world

A unitary with a unitary corner does not leave that corner. A world with two interfaces has one such block for each. -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Shared.Quantum
open scoped Kronecker
variable {Q R W : Type} [Fintype Q] [Fintype R] [Fintype W] [DecidableEq W]

/-! ## The two interfaces -/

section
variable (S : StatefulOracle Q) (O : Op R) (t : ℕ)

theorem actsOn_beside_left : ActsOn ((S.beside O).call t) (fun z : Q × S.Memory => (.inl z.1, z.2)) (S.call t) :=
  fun ψ z => by simp [mulVec, dotProduct, either, Fintype.sum_prod_type]

theorem actsOn_beside_right (m : S.Memory) : ActsOn ((S.beside O).call t) (fun x => (.inr x, m)) O :=
  fun ψ z => by simp [mulVec, dotProduct, either, Fintype.sum_prod_type, Matrix.one_apply]

theorem beside_inl (ψ : Ket (((Q ⊕ R) × W) × S.Memory)) (x w m) :
    (onOuter ((S.beside O).call t) *ᵥ ψ) ((.inl x, w), m) = (S.call t *ᵥ fun p => ψ ((.inl p.1, w), p.2)) (x, m) :=
  ((ActsOn.onOuter ((S.beside O).call t) w).trans (actsOn_beside_left S O t) ψ (x, m) :)

theorem beside_inr (ψ : Ket (((Q ⊕ R) × W) × S.Memory)) (x w m) :
    (onOuter ((S.beside O).call t) *ᵥ ψ) ((.inr x, w), m) = (O *ᵥ fun y => ψ ((.inr y, w), m)) x :=
  ((ActsOn.onOuter ((S.beside O).call t) w).trans (actsOn_beside_right S O t m) ψ x :)

end

variable [DecidableEq Q] [DecidableEq R]

/-! ## Unitary corners -/

omit [DecidableEq Q] in
/-- A part of a vector has the whole length only if there is nothing else. -/
theorem normSq_comp_eq_iff {ι : Q → R} (injective : ι.Injective) (ψ : Ket R) :
    normSq (fun w => ψ (ι w)) = normSq ψ ↔ ∀ x ∉ Set.range ι, ψ x = 0 := by
  rw [normSq, normSq, ← Finset.sum_image (f := fun x => ‖ψ x‖ ^ 2) injective.injOn,
    ← Finset.sum_add_sum_compl (Finset.univ.image ι), left_eq_add,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _]
  simp

namespace ActsOn
variable {U' : Op R} {U : Op Q} {ι : Q → R}

/-- A unitary that acts as a unitary on a block does not leave that block. -/
theorem support (h : ActsOn U' ι U) (injective : ι.Injective) (hU' : IsUnitary U') (hU : IsUnitary U) {ψ : Ket R}
    (inside : ∀ x ∉ Set.range ι, ψ x = 0) : ∀ x ∉ Set.range ι, (U' *ᵥ ψ) x = 0 := by
  rwa [← normSq_comp_eq_iff injective, funext (h ψ), hU.normSq_mulVec, hU'.normSq_mulVec, normSq_comp_eq_iff injective]

theorem of_entries (injective : ι.Injective) (hU' : IsUnitary U') (hU : IsUnitary U)
    (entries : ∀ a b, U' (ι a) (ι b) = U a b) : ActsOn U' ι U := fun ψ a => by
  have row {T : Type} [Fintype T] [DecidableEq T] {V : Op T} (unitary : IsUnitary V) (t : T) : normSq (V t) = 1 := by
    simpa [normSq] using (unitary.conjTranspose.isState_mulVec (isState_ket t)).normSq_eq
  have outside := (normSq_comp_eq_iff injective (U' (ι a))).1 (by rw [funext (entries a), row hU, row hU'])
  exact (Fintype.sum_of_injective ι injective _ _ (fun x hx => mul_eq_zero_of_left (outside x hx) _)
    fun b => congrArg (· * _) (entries a b).symm).symm

theorem entries (h : ActsOn U' ι U) (injective : ι.Injective) (a b : Q) : U' (ι a) (ι b) = U a b := by
  have basis : (fun a => ket (ι b) (ι a)) = ket b := funext fun a => by simp [ket_apply, injective.eq_iff]
  have := h (ket (ι b)) a
  rwa [basis, mulVec_ket, mulVec_ket] at this

end ActsOn
end QuantumIdealCipher
