import Vrf.Qrom.Witness.Trees
/-! # Points that name a statement -/
noncomputable section
namespace Vrf.Qrom.Normal.Trees.Witness
open Classical Vrf.Core Function Fintype
/-- On one tree with residue masks at nine groups, each statement is named by a point of the work of a counter, which names no other. -/
theorem names_met : ∃ tree formed e, Form (form tree formed) ∧ subject.Fair 1 ∧ ∀ v, ∃ z,
    (whole (form tree formed) e fun _ => ()).names z (subject.st () () v) ∧
    ∀ v', (whole (form tree formed) e fun _ => ()).names z (subject.st () () v') → v' = v := by
  obtain ⟨tree, formed, f, ⟨e⟩, -, a, -⟩ := claim
  refine ⟨tree, formed, e, f, a, fun v => ?_⟩
  let u : Script := ((v, 0, (fun _ _ => 0, 0, 0), ()), none, fun _ => none, none)
  exact ⟨.grind (e u) ⟨0, Nat.two_pow_pos 32⟩, ⟨u, rfl, rfl⟩, fun v' ⟨w, p, q⟩ => q.symm.trans (congrArg (·.1.1) (e.injective p)).symm⟩
end Vrf.Qrom.Normal.Trees.Witness
