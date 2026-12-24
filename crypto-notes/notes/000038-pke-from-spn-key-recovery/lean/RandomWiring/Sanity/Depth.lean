import RandomWiring.Depth
import Shared.Complexity.Boolean.Depth
import Shared.Complexity.Circuit.Bool

/-! # Our depth is the depth of circuits -/

namespace RandomWiring.Sanity
open Complexity

/-- A function has depth `e` exactly if one of the shared library's circuits of depth `e`, with any gates of fan-in two,
computes it from the bits of its input. -/
theorem hasDepth_iff_inDepth {X : Type} [Bits X] {e : ℕ} {f : X → F2} :
    HasDepth e f ↔ ∃ g, InDepth g e ∧ f = fun x => F2.ofBool (g fun i => F2.toBool (bit i x)) := by
  constructor
  · intro shallow
    induction shallow with
    | leaf input =>
      obtain ⟨i, rfl⟩ | ⟨c, rfl⟩ := input
      · exact ⟨_, .input i, by simp⟩
      · exact ⟨_, .const (F2.toBool c), by simp⟩
    | gate op _ _ left right =>
      obtain ⟨g, left, rfl⟩ := left
      obtain ⟨g', right, rfl⟩ := right
      exact ⟨_, .op (fun b c => F2.toBool (op (F2.ofBool b) (F2.ofBool c))) left right, by simp⟩
  · rintro ⟨g, ⟨_, circuit⟩, rfl⟩
    refine circuit.binary_induction (P := fun e g => HasDepth e fun x => F2.ofBool (g fun i => F2.toBool (bit i x)))
      (fun _ i => by simpa using .bit i) (fun _ _ => .const _) fun _ op _ _ left right => ?_
    simpa using left.gate (fun b c => F2.ofBool (op (F2.toBool b) (F2.toBool c))) right

end RandomWiring.Sanity
