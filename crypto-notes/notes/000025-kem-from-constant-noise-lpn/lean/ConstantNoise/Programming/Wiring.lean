import ConstantNoise.Programming.Branching
import Shared.Cryptography.Spaces

/-! # Formats are wiring

Writing a value as a string, or reading it as a value of another type, only rearranges its bits. -/

noncomputable section
namespace ConstantNoise
open Complexity
variable {α β γ : Type} [Bits α] [Bits β] [Bits γ] {a b : ℕ}

def pairOrder (e : Idx α ≃ Fin a) (e' : Idx β ≃ Fin b) : Idx (α × β) ≃ Fin (a + b) :=
  (Equiv.sumCongr e e').trans finSumFinEquiv

def arrayOrder (l : ℕ) (e : Idx α ≃ Fin a) : Idx (Fin l → α) ≃ Fin (l * a) :=
  (Equiv.sigmaEquivProdOfEquiv fun _ : Fin l => e).trans finProdFinEquiv

/-- The string of a value lists its bits in some order. -/
class Wired (α : Type) [Bits α] [Format α] : Prop extends LawfulFormat α where
  order : ∃ order : Idx α ≃ Fin (bitLength α), ∀ (x : α) j, tape x (order j) = bit j x

variable [Format α] [Format β] [Wired α] [Wired β]

instance : Wired F2 :=
  ⟨⟨fun _ => (0 : Fin 1), fun _ => (), fun _ => rfl, fun i => Subsingleton.elim (α := Fin 1) _ _⟩, fun _ _ => rfl⟩

instance : Wired (α × β) where
  order := by
    obtain ⟨e, he⟩ := Wired.order (α := α)
    obtain ⟨e', he'⟩ := Wired.order (α := β)
    refine ⟨pairOrder e e', fun ⟨x, y⟩ j => (tape_prod x y _).trans ?_⟩
    rcases j with j | j
    · exact (ite_eq_left (e j).2).trans (he x j)
    · exact (ite_eq_right (Nat.not_lt.2 (Nat.le_add_right _ (e' j)))).trans
        ((congrArg (tape y) (Nat.add_sub_cancel_left _ (e' j))).trans (he' y j))

instance {l : ℕ} : Wired (Fin l → α) where
  order := by
    obtain ⟨e, he⟩ := Wired.order (α := α)
    refine ⟨arrayOrder l e, fun x j => Eq.trans ?_ ((tape_array x j.1 (e j.2).2).trans (he _ j.2))⟩
    exact congrArg (tape x) (show e j.2 + bitLength α * j.1 = _ by ring)

theorem len_eq_bitLength : len α = bitLength α :=
  (Wired.order (α := α)).elim fun e _ => (Nat.card_congr e).trans (Nat.card_fin _)

@[fun_prop] theorem isProj_tape {f : γ → α} (i : ℕ) (h : IsProj f) : IsProj fun x => tape (f x) i := by
  obtain ⟨e, he⟩ := Wired.order (α := α)
  by_cases lt : i < bitLength α
  · simpa only [← he, Equiv.apply_symm_apply] using h.bit (e.symm ⟨i, lt⟩)
  · simpa only [tape_of_le _ (Nat.not_lt.1 lt)] using IsProj.const 0

theorem isProj_ofBits {s : γ → Tape} (h : ∀ i, IsProj fun x => s x i) : IsProj fun x => (ofBits (s x) : β) := fun j => by
  obtain ⟨e, he⟩ := Wired.order (α := β)
  simp only [← he, tape_ofBits _ (e j).2]
  exact h _ ()

@[fun_prop] theorem isProj_reread {f : γ → α} (h : IsProj f) : IsProj fun x => (reread (f x) : β) :=
  isProj_ofBits fun i => isProj_tape i h

end ConstantNoise
