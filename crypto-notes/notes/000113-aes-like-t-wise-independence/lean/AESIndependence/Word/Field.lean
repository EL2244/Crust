import Mathlib

/-! # The units of a binary field -/

namespace AESIndependence.Word
open Finset

variable {F : Type} [Field F] [Fintype F]

theorem sum_eq_add_sum_units [DecidableEq F] {M : Type} [AddCommMonoid M] (φ : F → M) :
    ∑ x, φ x = φ 0 + ∑ c : Fˣ, φ c := by
  rw [← add_sum_erase _ _ (mem_univ (0 : F))]
  exact congrArg _ (sum_bij (fun (c : Fˣ) _ => (c : F)) (fun c _ => by simp) (fun _ _ _ _ => Units.ext)
    (fun x hx => ⟨Units.mk0 x (ne_of_mem_erase hx), mem_univ _, rfl⟩) fun _ _ => rfl).symm

theorem cast_card_units [DecidableEq F] : (Fintype.card Fˣ : ℝ) = Fintype.card F - 1 := by
  rw [Fintype.card_eq_card_units_add_one (α := F)]; simp

theorem cast_card_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.2 Fintype.card_pos

theorem mul_self_bijective [CharP F 2] : Function.Bijective fun c : Fˣ => c * c :=
  Finite.injective_iff_bijective.1 fun c d h =>
    Units.ext (CharTwo.sq_inj.1 (by simpa [sq] using congrArg Units.val h))

end AESIndependence.Word
