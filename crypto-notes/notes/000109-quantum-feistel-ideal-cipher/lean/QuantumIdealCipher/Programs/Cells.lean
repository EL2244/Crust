import QuantumIdealCipher.Programs.Shuffle

/-! # The cells of a table

A cell, like a slot, holds an entry or is empty. An empty one has no tag, and its words are zero. This file says what
the cells of a table look like when the table holds a given set. -/

noncomputable section
namespace QuantumIdealCipher
variable {σ : Shape} {s : ℕ} {V V' : Type}

/-- The things in the occupied cells or slots. -/
def contents {α ι : Type} (slot : ι → Option α) : Set α := {a | ∃ i, slot i = some a}

theorem Table.tag_cell (T : Table σ s V) : (fun k => (T.cell k).map Entry.tag) = T.1.1 := by
  simp [cell, Function.comp_def]

variable [AddCommGroup V]

/-- A word of an entry, or zero if there is no entry. -/
def wordOf (e : Option (Entry σ V)) (p : σ.Part) : V := e.elim 0 (·.word p)

theorem eq_iff_wordOf {e e' : Option (Entry σ V)} :
    e = e' ↔ e.map Entry.tag = e'.map Entry.tag ∧ ∀ p, wordOf e p = wordOf e' p := by
  cases e <;> cases e' <;> simp [wordOf, Entry.ext_iff, funext_iff]

theorem map_wordOf [Module F2 V] [AddCommGroup V'] [Module F2 V'] (f : V →ₗ[F2] V') (e : Option (Entry σ V))
    (p : σ.Part) : f (wordOf e p) = wordOf (e.map (Entry.map f)) p := by
  cases e <;> simp [wordOf, Entry.map]

namespace Table
variable {T : Table σ s V} {A : Set (Entry σ V)}

theorem cell_of (cell : Fin s → Option (Entry σ V)) (dice) : (of cell dice).cell = cell := by
  funext k
  cases entry : cell k <;> simp [Table.cell, of, entry]

theorem contents_cell (h : T.Holds A) : contents T.cell = A := by
  obtain ⟨cell, dice, t, arranged, rfl⟩ := h.arranged
  rw [cell_of]
  exact (Set.ext arranged.mem).symm

theorem cell_once (h : T.Holds A) : ∀ k k' e, T.cell k = some e → T.cell k' = some e → k = k' := by
  obtain ⟨cell, dice, t, arranged, rfl⟩ := h.arranged
  rw [cell_of]
  exact arranged.once

theorem word_eq (h : T.Holds A) (k : Cells σ s) : T.2 k = wordOf (T.cell k.1) k.2 := by
  obtain ⟨cell, dice, t, -, rfl⟩ := h.arranged
  rw [cell_of]
  rfl

theorem word_mem [Module F2 V] {U : Submodule F2 V} (h : T.Holds A) (inside : ∀ e ∈ A, ∀ p, e.word p ∈ U)
    (k : Cells σ s) : T.2 k ∈ U := by
  rw [word_eq h]
  cases entry : T.cell k.1 with
  | none => exact U.zero_mem
  | some e => exact inside e ((contents_cell h).subset ⟨_, entry⟩) _

end Table
end QuantumIdealCipher
