import Mathlib
import Foundations.Extra

/-! # Helpers, frames and frame pairs

The finite index sets of Definitions 24.20 and 24.26. A frame g indexes one of the tables m_g of the noise, and each
noise product has a pair of frames (`Slot`). The helpers of a noise product need other codes than its own two frames, so
helpers come in variants, one of which is always free. There are seven variants here, where the paper has three, and
hence 57 frames in place of 25. Sides, modes and sheets are Booleans. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Noise

/-- A sort (Definition 24.20): a variant and a side. -/
abbrev Srt : Type := Fin 7 × Bool

/-- A helper (Definition 24.20): a sort and a mode, which is `false` for inputs and `true` for edges. -/
abbrev Helper : Type := Srt × Bool

/-- A frame (Definition 24.26): the frame g_*, written `none`, or a sheet and a helper. -/
abbrev Frame : Type := Option (Bool × Helper)

/-- A frame pair: one frame for each side. -/
abbrev Slot : Type := Bool → Frame

/-- The variant `o` avoids the frame `g` unless `g` is a helper of this variant on the sheet `c`. -/
def Avoids (c : Bool) (o : Fin 7) (g : Frame) : Prop := ∀ h, g = some (c, h) → h.1.1 ≠ o

instance (c o g) : Decidable (Avoids c o g) := inferInstanceAs (Decidable (∀ _, _))

/-- Two frames rule out at most two variants. -/
theorem exists_avoids (c : Bool) (g : Slot) : ∃ o, ∀ a, Avoids c o (g a) := by
  let t (a : Bool) : Fin 7 := ((g a).map (·.2.1.1)).getD 0
  obtain ⟨o, h⟩ : ∃ o, t false ≠ o ∧ t true ≠ o := by
    generalize t false = a, t true = b
    revert a b
    decide
  refine ⟨o, fun a h' e => ?_⟩
  have : t a = h'.1.1 := by simp [t, e]
  cases a <;> simp_all

/-- The variant of a frame pair on the sheet `c`: the least variant that avoids both frames. -/
@[irreducible] def Slot.type (c : Bool) (g : Slot) : Fin 7 :=
  Finset.min' {o | ∀ a, Avoids c o (g a)} (by simpa [Finset.Nonempty] using exists_avoids c g)

theorem Slot.avoids_type (c : Bool) (g : Slot) (a : Bool) : Avoids c (g.type c) (g a) := by
  unfold type
  exact (Finset.mem_filter.1 (Finset.min'_mem {o | ∀ a, Avoids c o (g a)} _)).2 a

theorem card_frame : Fintype.card Frame = 57 := by simp

theorem card_slot : Fintype.card Slot = 3249 := by
  rw [Fintype.card_fun, card_frame, Fintype.card_bool]
  all_goals rfl

end Pke.IndependentFactors.Noise
