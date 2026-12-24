import Shared.Complexity.PolyTime.Machine.Gates

noncomputable section

/-! A map computed in polynomial time has circuits of polynomial size. -/

namespace Complexity

universe u

variable {α : Type u} {e : α → Tree} {X Y : α → Type} [∀ a, Bits (X a)] [∀ a, Coded (X a)] [∀ a, Coded (Idx (X a))]
  [∀ a, Bits (Y a)] [∀ a, Coded (Y a)] [∀ a, Coded (Idx (Y a))]

theorem PTime.hasCirc {f : ∀ a, X a → Y a} (hf : PTime (ext e X) fun p => f p.1 p.2) (hX : PSpace e X)
    (hY : PSpace e Y) : ∃ s, PBound e s ∧ ∀ a, HasCirc (f a) (s a) := by
  have base : PTree (fun p : Σ a, X a => .node (e p.1) (enc (Complexity.bits p.2))) fun p => e p.1 := PTree.self.fst
  obtain ⟨s, C, hC, run⟩ := exists_uGates_on (val := fun _ => Complexity.bits) (f := fun a x => Complexity.bits (f a x))
    (.bits (hY.read.pull _ base) (hY.idx.pull _ base) (hf.pull (fun p => p) (base.node hX.write))) hX.idx hY.idx
  exact ⟨s, hC.size.pbound, fun a => hasCirc_iff_gates.2 ⟨C a, run a⟩⟩

end Complexity
