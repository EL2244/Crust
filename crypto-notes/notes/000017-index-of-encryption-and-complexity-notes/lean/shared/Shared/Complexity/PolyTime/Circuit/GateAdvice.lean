import Shared.Complexity.PolyTime.Circuit.Gates

/-! Relative to its lists of gates, a family of circuits is computed. -/

noncomputable section

namespace Complexity

universe u

variable {α : Type u} {e : α → Tree} {X Y : α → Type} [∀ a, Bits (X a)] [∀ a, Coded (X a)] [∀ a, Coded (Idx (X a))]
  [∀ a, Bits (Y a)] [∀ a, Coded (Y a)] [∀ a, Coded (Idx (Y a))]

/-- A family with small circuits is computed relative to small advice from which the given advice can be
recovered. -/
theorem exists_advice {f : ∀ a, X a → Y a} {c : α → ℕ} (h : ∀ a, HasCirc (f a) (c a)) (hc : PBound e c)
    (hX : PSpace e X) (hY : PSpace e Y) :
    ∃ e' : α → Tree, PTree e' e ∧ (PBound e fun a => (e' a).size) ∧ PTime (ext e' X) fun p => f p.1 p.2 := by
  choose C hC using fun a => hasCirc_iff_gates.1 (h a)
  obtain ⟨gates, small, hC'⟩ := exists_uGates C hX.idx hY.idx hc
  refine ⟨fun a => .node (e a) (gates a), PTree.self.fst, (PBound.size.add small).add (.const 1), ?_⟩
  let e' := ext (fun a => .node (e a) (gates a)) X
  have inp := hX.pull (e' := e') Sigma.fst PTree.self.fst.fst
  have out := hY.pull (e' := e') Sigma.fst PTree.self.fst.fst
  have run := (hC'.pull (e' := e') Sigma.fst PTree.self.fst.snd).run out.idx
  have value := run.subst (f := fun p x => (C p.1).run x) (.bits inp.read inp.idx .var)
  exact out.of_bits (value.unlam.congr fun p => (congrFun (hC ..) _).symm)

end Complexity
