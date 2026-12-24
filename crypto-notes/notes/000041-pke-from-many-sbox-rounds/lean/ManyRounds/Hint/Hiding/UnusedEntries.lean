import ManyRounds.Cipher.Invertible
import ManyRounds.Hint.Hiding.AllowedEntries
import ManyRounds.Hint.Hiding.Seeds

/-! # Nothing but a fresh mask depends on its entry

Call two keys alike if they differ only in entries of round j + 1 that are used by fresh masks of stage j or not at all.
This is an equivalence relation. Within a class, the secret and the sender's record depend on the key only through the
published differences of the masks of stage j. -/

noncomputable section
namespace ManyRounds.Hiding
open Pke Finset Function Classical

open Lists

variable {D u R : ℕ} {C : Design D u} {L : Lists C R}

section
variable (P : ∀ j : Fin R, L.Placement j) (pools : ∀ j : Fin R, L.Pools j) (j : Fin R)

/-- The entry w of the cell β in round j + 1 is allowed, or is used by a plaintext of the stages up to j that is not a
fresh mask of stage j. -/
def Used (key : C.Key R) (β : Cell D) (w : Word C.K) : Prop :=
  (∀ s, Special (β s) → w s = 0) ∨ (∃ i < j, ∃ σ, key.state (j + 1) ((P i).selected key (pools i) σ) β = w) ∨
    ∃ σ, (∀ m, σ = .inl m → ¬Fresh P key pools j m) ∧ key.state (j + 1) ((P j).selected key (pools j) σ) β = w

structure Alike (key key' : C.Key R) : Prop where
  other : ∀ i, i ≠ j.val + 1 → key'.layer i = key.layer i
  used : ∀ β w, Used P pools j key β w → (key'.layer (j + 1) β).1 w = (key.layer (j + 1) β).1 w

theorem Alike.refl (key : C.Key R) : Alike P pools j key key := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

instance (key : C.Key R) : Nonempty {key' // Alike P pools j key key'} := ⟨⟨key, .refl ..⟩⟩

end

namespace Alike
variable {P : ∀ j : Fin R, L.Placement j} {pools : ∀ j : Fin R, L.Pools j} {j : Fin R} {key key' : C.Key R}
  {p : State D C.K} (h : Alike P pools j key key')
include h

theorem agree : AgreeOnAllowed key key' := fun i β w allowed => by
  by_cases same : i = j + 1
  · exact same ▸ h.used β w (.inl allowed)
  · rw [h.other i same]

theorem state : key'.state (j + 1) = key.state (j + 1) := Design.Key.state_congr fun i lt => h.other i (Nat.ne_of_lt lt)

theorem encrypt (used : ∀ β, Used P pools j key β (key.state (j + 1) p β)) : key'.encrypt p = key.encrypt p := by
  have boxes (i : ℕ) : substitute (key'.layer i) (key.state i p) = substitute (key.layer i) (key.state i p) := by
    by_cases same : i = j + 1
    · exact same ▸ funext fun β => h.used β _ (used β)
    · rw [h.other i same]
  have states (i : ℕ) : key'.state i p = key.state i p := by
    induction i with
    | zero => rfl
    | succ i ih => simp only [Design.Key.state, Design.round, ih, boxes]
  simp only [Design.Key.encrypt, states, boxes]

/-- Conversely, the ciphertext determines the outputs of round j + 1, because the later rounds are fixed. -/
theorem outputs_eq (same : key'.encrypt p = key.encrypt p) :
    substitute (key'.layer (j + 1)) (key.state (j + 1) p) = substitute (key.layer (j + 1)) (key.state (j + 1) p) := by
  refine Nat.le_induction (m := j + 1) (P := fun i _ => substitute (key'.layer i) (key'.state i p) =
    substitute (key.layer i) (key.state i p) → _) (fun same => ?_) (fun i le ih same => ih ?_) R j.2 same
  · rwa [h.state] at same
  · rw [h.other (i + 1) (by omega)] at same
    exact C.mix_injective i (substitute_injective _ same)

/-- The pools of the later stages stay in position 0. -/
theorem encrypt_alive {i : ℕ} (later : j < i) (alive : Alive L.kept key i p) : key'.encrypt p = key.encrypt p :=
  h.encrypt fun β => .inl ((alive.mono later).allowed β)

variable (large : Large R D u)
include large

theorem fresh (m : L.Mask j) : Fresh P key' pools j m ↔ Fresh P key pools j m := by
  simp only [Fresh, h.state, h.agree.mask, h.agree.selected large]

theorem used_iff (β : Cell D) (w : Word C.K) : Used P pools j key' β w ↔ Used P pools j key β w := by
  simp only [Used, h.fresh large, h.state, h.agree.selected large]

/-- Only the ciphertexts of the fresh masks may change. -/
theorem encrypt_selected (i : Fin R) (σ : L.Slot i) (stale : i = j → ∀ m, σ = .inl m → ¬Fresh P key pools i m) :
    key'.encrypt ((P i).selected key' (pools i) σ) = key.encrypt ((P i).selected key (pools i) σ) := by
  rw [h.agree.selected large]
  rcases lt_trichotomy i j with lt | rfl | lt
  · exact h.encrypt fun β => .inr (.inl ⟨i, lt, σ, rfl⟩)
  · exact h.encrypt fun β => .inr (.inr ⟨σ, stale rfl, rfl⟩)
  · rcases pick_mem_or_zero (candidates L.kept key i ((P i).request key (pools i) σ)) (pools i σ) with mem | zero
    · exact h.encrypt_alive lt (mem_candidates.1 mem).1
    · rw [Placement.selected, zero]
      exact h.encrypt fun β => .inl fun s _ => by rw [key.state_zero_plaintext]; rfl

theorem view_eq {hash : Hashes L} {answered prepared : ℕ} (le : answered ≤ prepared)
    (later : j < prepared)
    (same : differences 0 (maskBit P ⟨key', pools, hash⟩ j) = differences 0 (maskBit P ⟨key, pools, hash⟩ j)) :
    view P answered prepared ⟨key', pools, hash⟩ = view P answered prepared ⟨key, pools, hash⟩ := by
  refine funext fun ⟨i, note⟩ => congrArg bitOf (propext ?_)
  cases note with
  | guess g => simp only [OnRecord, h.agree.guess large]
  | hash m y => rfl
  | answer e => simp only [OnRecord, h.agree.positive large]
  | shown σ y => simp only [OnRecord, h.encrypt_selected large i (.inr σ) fun _ _ eq => by cases eq]
  | difference m =>
    refine and_congr_right fun _ => Eq.congr_left ?_
    by_cases stage : i = j
    · subst stage
      exact congrFun same m
    · simp only [maskBit, ← Placement.selected_mask, h.encrypt_selected large i _ fun eq => absurd eq stage]
  | member σ k x y =>
    have alive : Alive L.kept key' prepared (pools i σ k) ↔ Alive L.kept key prepared (pools i σ k) :=
      ⟨fun alive => (h.agree.symm.alive alive).1, fun alive => (h.agree.alive alive).1⟩
    simp only [OnRecord, alive]
    exact and_congr_right fun _ => and_congr_right fun alive => by
      rw [(h.agree.alive (alive.mono le)).2, h.encrypt_alive later alive]

end Alike

theorem alike_equivalence (large : Large R D u) (P : ∀ j : Fin R, L.Placement j) (pools : ∀ j : Fin R, L.Pools j)
    (j : Fin R) : Equivalence (Alike P pools j) where
  refl := Alike.refl P pools j
  symm h := ⟨fun i ne => (h.other i ne).symm, fun β w used => (h.used β w ((h.used_iff large β w).1 used)).symm⟩
  trans h h' := ⟨fun i ne => (h'.other i ne).trans (h.other i ne),
    fun β w used => (h'.used β w ((h.used_iff large β w).2 used)).trans (h.used β w used)⟩

end ManyRounds.Hiding
