import Shared.Quantum.Circuits.Attackers
import Shared.Quantum.Programs.Padding

/-! # Placing a state on some of the qubits of a circuit -/

noncomputable section
namespace SymmetricActions.Quantum
open Matrix Function Complexity Shared.Quantum

/-! ## Renaming the basis vectors -/

section Push
variable {X Y Z : Type} {f : X → Y} {g : Y → Z}

/-- Sends `ψ` to `∑ ψ x • |f x⟩`, for an injective `f`. -/
def push (f : X → Y) : Ket X →ₗ[ℂ] Ket Y := ExtendByZero.linearMap ℂ f

theorem push_apply (hf : Injective f) (ψ : Ket X) (x : X) : push f ψ (f x) = ψ x := hf.extend_apply ψ 0 x

theorem push_of_forall_ne (ψ : Ket X) {y : Y} (h : ∀ x, f x ≠ y) : push f ψ y = 0 :=
  extend_apply' ψ (0 : Ket Y) y (not_exists.2 h)

theorem eq_push (hf : Injective f) {ψ : Ket X} {φ : Ket Y} (inside : ∀ x, φ (f x) = ψ x)
    (outside : ∀ y, (∀ x, f x ≠ y) → φ y = 0) : φ = push f ψ := by
  ext y
  by_cases! h : ∃ x, f x = y
  · obtain ⟨x, rfl⟩ := h
    rw [inside, push_apply hf]
  · rw [outside y h, push_of_forall_ne ψ h]

theorem push_id (ψ : Ket X) : push id ψ = ψ := extend_id ψ 0

theorem push_push (hf : Injective f) (hg : Injective g) (ψ : Ket X) : push g (push f ψ) = push (g ∘ f) ψ :=
  (hf.extend_comp hg ψ 0).symm

variable [Fintype X]

theorem push_eq_basisMap [DecidableEq Y] (hf : Injective f) (ψ : Ket X) : push f ψ = basisMap f *ᵥ ψ :=
  (eq_push hf (basisMap_mulVec_image hf ψ) fun y h => Finset.sum_eq_zero fun x _ =>
    mul_eq_zero_of_left (ite_eq_right (h x).symm) _).symm

variable [Fintype Y]

theorem normSq_push (hf : Injective f) (ψ : Ket X) : normSq (push f ψ) = normSq ψ := by
  classical
  rw [push_eq_basisMap hf, (isIsometry_basisMap hf).normSq_mulVec]

theorem norm₂_push_sub (hf : Injective f) (ψ φ : Ket X) : ‖push f ψ - push f φ‖₂ = ‖ψ - φ‖₂ := by
  rw [← map_sub, norm₂_eq_sqrt, norm₂_eq_sqrt, normSq_push hf]

end Push

/-! ## Blank qubits -/

variable {ι κ X : Type}

theorem pad_inl (v : ι → Bool) : pad (Embedding.inl : ι ↪ ι ⊕ κ) v = Sum.elim v fun _ => false := overwrite_inl ..

variable [Bits X] [Faithful X]

theorem toBools_injective : Injective (toBools : X → _) := qubits_injective

/-- Puts a state on the qubits `w`, and leaves the other qubits blank. -/
def placeKet (w : Idx X ↪ ι) : Ket X →ₗ[ℂ] Ket (ι → Bool) := push (pad w ∘ toBools)

theorem pad_toBools_injective (w : Idx X ↪ ι) : Injective (pad w ∘ (toBools : X → _)) :=
  (pad_injective w).comp toBools_injective

theorem placeKet_trans (w : Idx X ↪ κ) (u : κ ↪ ι) (ψ : Ket X) : placeKet (w.trans u) ψ = push (pad u) (placeKet w ψ) := by
  rw [placeKet, placeKet, push_push (pad_toBools_injective w) (pad_injective u)]
  exact congrArg (push · ψ) (funext fun _ => pad_trans ..)

/-- Further blank qubits change nothing. -/
theorem onWires_placeKet [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (w : Idx X ↪ κ) (u : κ ↪ ι)
    (U : Op (κ → Bool)) (ψ : Ket X) : onWires u U *ᵥ placeKet (w.trans u) ψ = push (pad u) (U *ᵥ placeKet w ψ) := by
  simp only [placeKet_trans, push_eq_basisMap (pad_injective u), mulVec_mulVec, onWires_mul_pad]

end SymmetricActions.Quantum
