import MonotoneMatching.Definitions

/-! # The value of a gate -/

namespace MonotoneMatching.MonotoneCircuit

variable {ι : Type} {C : MonotoneCircuit ι} {X Y : Set ι} {g : Fin C.size}

theorem fires_input {i : ι} (h : C.gate g = .input i) : C.Fires X g ↔ i ∈ X :=
  ⟨by rintro (⟨h', hi⟩ | ⟨h'⟩ | ⟨h'⟩) <;> cases h.symm.trans h'; exact hi, .input h⟩

theorem fires_and {s : Set (Fin C.size)} (h : C.gate g = .and s) : C.Fires X g ↔ ∀ g' ∈ s, C.Fires X g' :=
  ⟨by rintro (⟨h'⟩ | ⟨h', all⟩ | ⟨h'⟩) <;> cases h.symm.trans h'; exact all, .and h⟩

theorem fires_or {s : Set (Fin C.size)} (h : C.gate g = .or s) : C.Fires X g ↔ ∃ g' ∈ s, C.Fires X g' :=
  ⟨by rintro (⟨h'⟩ | ⟨h'⟩ | ⟨h', child, fires⟩) <;> cases h.symm.trans h'; exact ⟨_, child, fires⟩,
    fun ⟨_, child, fires⟩ => .or h child fires⟩

/-- Induction from the input gates to the output gate. -/
@[elab_as_elim] theorem gate_induction (C : MonotoneCircuit ι) {motive : Fin C.size → Prop}
    (input : ∀ g i, C.gate g = .input i → motive g)
    (and : ∀ g s, C.gate g = .and s → (∀ g' ∈ s, motive g') → motive g)
    (or : ∀ g s, C.gate g = .or s → (∀ g' ∈ s, motive g') → motive g) (g : Fin C.size) : motive g :=
  match h : C.gate g with
  | .input i => input g i h
  | .and s => and g s h fun g' _ => gate_induction C input and or g'
  | .or s => or g s h fun g' _ => gate_induction C input and or g'
termination_by g.val
decreasing_by all_goals exact C.acyclic g g' (by rwa [h])

theorem Fires.mono (h : C.Fires X g) (hXY : X ⊆ Y) : C.Fires Y g := by
  induction h with
  | input h hi => exact .input h (hXY hi)
  | and h _ ih => exact .and h ih
  | or h child _ ih => exact .or h child ih

/-- A monotone circuit computes a monotone function. -/
theorem Accepts.mono (h : C.Accepts X) (hXY : X ⊆ Y) : C.Accepts Y := Fires.mono h hXY

end MonotoneMatching.MonotoneCircuit
