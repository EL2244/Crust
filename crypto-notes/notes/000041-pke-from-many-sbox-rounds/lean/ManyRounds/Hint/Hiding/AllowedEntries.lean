import ManyRounds.Hint.Slots
import ManyRounds.Hint.Views

/-! # Asking and selecting look only at allowed entries

The answers, the guesses and the choice of all the selected plaintexts depend on a target only through position 0 of its
lines. This is why the special columns are kept at 0. -/

noncomputable section
namespace ManyRounds.Hiding
open Pke Finset Function Classical

open Lists

variable {D u R : ℕ} {C : Design D u} {L : Lists C R}

def AgreeOnAllowed (key key' : C.Key R) : Prop :=
  ∀ i β w, (∀ s, Special (β s) → w s = 0) → (key'.layer i β).1 w = (key.layer i β).1 w

namespace AgreeOnAllowed
variable {key key' : C.Key R} {kept : ℕ → Finset (Word C.K)} {i : ℕ} {p : State D C.K} (h : AgreeOnAllowed key key')
include h

theorem symm : AgreeOnAllowed key' key := fun i β w allowed => (h i β w allowed).symm

theorem round {x : State D C.K} (allowed : Allowed x) : C.round i (key'.layer i) x = C.round i (key.layer i) x :=
  congrArg (C.mix i) (funext fun β => h i β _ (allowed β))

theorem alive (alive : Alive kept key i p) : Alive kept key' i p ∧ key'.state i p = key.state i p := by
  induction i with
  | zero => exact ⟨⟨alive.1, fun _ lt => absurd lt (Nat.not_lt_zero _)⟩, rfl⟩
  | succ i ih =>
    obtain ⟨before, retained⟩ := alive_succ.1 alive
    rw [alive_succ, Design.Key.state, (ih before).2]
    exact ⟨⟨(ih before).1, retained⟩, h.round before.allowed⟩

theorem candidates_eq (ρ : Request C) : candidates kept key' i ρ = candidates kept key i ρ := by
  ext p
  rw [mem_candidates, mem_candidates]
  exact ⟨fun ⟨alive, met⟩ => ⟨(h.symm.alive alive).1, (h.symm.alive alive).2 ▸ met⟩,
    fun ⟨alive, met⟩ => ⟨(h.alive alive).1, (h.alive alive).2 ▸ met⟩⟩

theorem mask (P : L.Placement i) (pools : L.Pools i) (m : L.Mask i) : P.mask key' pools m = P.mask key pools m := by
  simp only [Placement.mask, h.candidates_eq]

theorem state_mask (P : L.Placement i) (pools : L.Pools i) (m : L.Mask i) :
    key'.state i (P.mask key pools m) = key.state i (P.mask key pools m) := by
  rcases (pick_mem_or_zero _ _ : P.mask key pools m ∈ _ ∨ P.mask key pools m = 0) with mem | zero
  · exact (h.alive (mem_candidates.1 mem).1).2
  · rw [show P.mask key pools m = 0 from zero, key.state_zero_plaintext, key'.state_zero_plaintext]

variable (large : Large R D u)
include large

theorem spare (c : Fin D) (k : Fin 4) : key'.layer i (C.spare i c k) = key.layer i (C.spare i c k) :=
  Subtype.ext (Equiv.ext fun w => h i _ w fun s special => absurd special (large.unrestricted_spare i c k s))

theorem oneSided : key'.oneSided i = key.oneSided i := by
  funext ν s
  simp only [Design.Key.oneSided, h.spare large]

theorem selected (P : L.Placement i) (pools : L.Pools i) (σ : L.Slot i) :
    P.selected key' pools σ = P.selected key pools σ := by
  rcases σ with m | ⟨_ | _ | _, _⟩ <;>
    simp only [Placement.selected, Placement.request, Placement.detour, h.candidates_eq, h.mask, h.state_mask,
      h.oneSided large]

theorem positive (e : L.Question i) : e.Positive key' ↔ e.Positive key := by
  simp only [Question.Positive, Test.line, h.round e.asks.1, h.round (Allowed.single (large.unrestricted_spare _ _ _) _)]

theorem guess : L.guess key' i = L.guess key i := by
  simp only [Lists.guess, h.spare large, h.oneSided large, h.positive large]

end AgreeOnAllowed

end ManyRounds.Hiding
