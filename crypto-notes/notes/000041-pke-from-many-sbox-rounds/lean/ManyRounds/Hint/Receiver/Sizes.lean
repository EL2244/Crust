import ManyRounds.Hint.Estimates
import ManyRounds.Hint.Receiver.Decides
import ManyRounds.Hint.Views

/-! # Everything in the dialogue ranges over a small type -/

noncomputable section
namespace ManyRounds
open Pke Finset Function Classical

variable {D u R j k : ℕ} {C : Design D u} {L : Lists C R}

/-- A polynomial in N that exceeds the number of states and the size of a pool. -/
def sizeBase (R D u : ℕ) : ℕ := (2 * 4 ^ u) ^ (R + gap R D)

private theorem le_sizeBase (h : k ≤ R + gap R D) : k ≤ sizeBase R D u :=
  (h.trans Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right 2 (Nat.pow_pos (by decide))) _)

private theorem pow_le_sizeBase (h : k ≤ gap R D) : (4 ^ u) ^ k ≤ sizeBase R D u :=
  (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) (h.trans (Nat.le_add_left _ R))).trans
    (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ Nat.zero_lt_two) _)

private theorem linear_le_sizeBase (h : k ≤ 4 * 2 ^ u) : k ≤ sizeBase R D u := by
  have := gap_ge (R := R) (D := D)
  have field : 2 ^ u ≤ (4 ^ u) ^ 2 := (Nat.pow_le_pow_left (by decide) u).trans (Nat.le_self_pow (by decide) _)
  refine le_trans ?_ (Nat.pow_le_pow_right (Nat.mul_pos Nat.zero_lt_two (Nat.pow_pos (by decide)))
    (show 2 ≤ R + gap R D by omega))
  rw [Nat.mul_pow]
  omega

private theorem within_gap (R D : ℕ) : D ^ 2 ≤ gap R D ∧ 2 * D ≤ gap R D ∧ 4 * D * (R + 1) ≤ gap R D := by
  have square : D ≤ D ^ 2 := Nat.le_self_pow (by decide) D
  have := Nat.le_mul_of_pos_left (n := R + 1) (D ^ 2) (Nat.succ_pos R)
  have := Nat.mul_le_mul_left (R + 1) square
  rw [gap, show 4 * D * (R + 1) = 4 * ((R + 1) * D) by ring]
  omega

private theorem repeats_le_field (R D u j : ℕ) : seedLength R D u ≤ 2 ^ u ∧ repeats R D u j ≤ 2 ^ u := by
  have := repeats_pow_le (R := R) (D := D) (u := u) j (k := 1) (Nat.mul_pos (by decide) gap_pos)
  rw [Nat.pow_one] at this
  exact ⟨(seedLength_le_repeats j).trans this, this⟩

theorem sizeBase_pow_le (pos : 0 < u) (c : ℕ) : sizeBase R D u ^ c ≤ (4 ^ u) ^ (2 * (R + gap R D) * c) := by
  rw [Nat.pow_mul, Nat.pow_mul, Nat.pow_two]
  exact Nat.pow_le_pow_left (Nat.pow_le_pow_left
    (Nat.mul_le_mul_right _ (le_trans (by decide) (Nat.le_self_pow (Nat.ne_of_gt pos) 4))) _) _

instance : IsBase (sizeBase R D u) := ⟨le_sizeBase (by have := gap_ge (R := R) (D := D); omega)⟩

namespace IsSmall

instance half : IsSmall (sizeBase R D u) (Fin 2) 1 := fin IsBase.two_le
instance stage : IsSmall (sizeBase R D u) (Fin R) 1 := fin (le_sizeBase (Nat.le_add_right _ _))
instance column : IsSmall (sizeBase R D u) (Fin D) 1 := fin (le_sizeBase (by have := within_gap R D; omega))

instance seedBit : IsSmall (sizeBase R D u) (Fin (seedLength R D u)) 1 :=
  fin (linear_le_sizeBase (by have := repeats_le_field R D u 0; omega))

instance group : IsSmall (sizeBase R D u) (Fin (3 * seedLength R D u)) 1 :=
  fin (linear_le_sizeBase (by have := repeats_le_field R D u 0; omega))

instance repetition : IsSmall (sizeBase R D u) (Fin (repeats R D u j)) 1 :=
  fin (linear_le_sizeBase (by have := repeats_le_field R D u j; omega))

instance position : IsSmall (sizeBase R D u) (Fin (numPositions R D u j)) 1 :=
  fin (linear_le_sizeBase ((Nat.succ_le_succ (Nat.div_le_self _ _)).trans (by have := Nat.two_pow_pos u; omega)))

instance pool : IsSmall (sizeBase R D u) (Fin (poolSize R D u)) 1 := fin (pow_le_sizeBase (within_gap R D).2.2)

instance field : IsSmall (sizeBase R D u) C.K 1 := of_card_le (linear_le_sizeBase (by rw [C.K.card]; omega))
instance word : IsSmall (sizeBase R D u) (Word C.K) 2 := pi (e := 1) fun _ => field
instance cell : IsSmall (sizeBase R D u) (Cell D) 2 := pi (e := 1) fun _ => column

instance state : IsSmall (sizeBase R D u) (State D C.K) 1 :=
  of_card_le (by rw [C.card_state]; exact pow_le_sizeBase (within_gap R D).1)

instance row : IsSmall (sizeBase R D u) (Fin D → Word C.K) 1 := of_card_le (by
  rw [Fintype.card_fun, C.card_word, Fintype.card_fin]
  exact pow_le_sizeBase (by have := within_gap R D; omega))

instance rows : IsSmall (sizeBase R D u) (Fin D → Fin 2 → Word C.K) 2 :=
  of_injective (f := fun x s c => x c s) (fun _ _ h => funext fun c => funext fun s => congrFun (congrFun h s) c)
    (h := pi (e := 1) fun _ : Fin 2 => row)

instance test : IsSmall (sizeBase R D u) (Test D (seedLength R D u)) 5 :=
  of_injective (f := fun τ : Test D (seedLength R D u) => (τ.column, τ.half, τ.whichPartner, τ.whichShift, τ.list))
    (by rintro ⟨⟩ ⟨⟩ h; cases h; rfl)

instance question : IsSmall (sizeBase R D u) (L.Question j) 6 := of_injective Lists.Question.injective

instance count : IsSmall (sizeBase R D u) (Fin (Fintype.card (L.Question j) + 1)) 7 :=
  ⟨inferInstance, by
    rw [Nat.card_fin]
    exact (IsBase.add_le (card_le (sizeBase R D u) (L.Question j)) (IsBase.one_le (e := 0))).trans
      (IsBase.pow_le (by omega))⟩

set_option synthInstance.maxSize 1024

instance shown : IsSmall (sizeBase R D u) (L.Shown j) 15 := of_injective (Lists.Shown.code_injective L j)
instance note : IsSmall (sizeBase R D u) (L.Note j) 30 := of_injective (Lists.Note.code_injective L j)
instance fact : IsSmall (sizeBase R D u) L.Fact 31 := sigma (e := 1) (e' := 30) fun _ => note

end IsSmall

/-- A party of the dialogue who sees X. -/
abbrev Lists.party {α : Type} (P : ∀ j : Fin R, L.Placement j) (X : L.Outcome → α) :
    Observer (sizeBase R D u) L.Outcome α := ⟨Lists.Good P, X⟩

theorem Lists.decides_onRecord (P : ∀ j : Fin R, L.Placement j) (answered prepared : ℕ) (j : Fin R) (note : L.Note j) :
    (party P (view P answered prepared)).Decides 0 fun ω => OnRecord P answered prepared ω j note :=
  .seen (fun x => x ⟨j, note⟩) (fun _ => rfl) (IsProj.apply (δ := fun _ => F2) _)

end ManyRounds
