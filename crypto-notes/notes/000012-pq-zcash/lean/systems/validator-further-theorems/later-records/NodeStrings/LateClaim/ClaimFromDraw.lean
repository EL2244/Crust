import NodeStrings.LateClaim.ReplayDraw
import NodeStrings.LateClaim.BranchNames
import NodeStrings.Code.Node
import Authority.Main
/-! The claim from Draw and the node's three clauses. -/
namespace ByteValidator
theorem run_none {c : Cfg} (z : c.delay = 0) (f r g bs) : theN.run c f r g bs = none := by_contra fun n => by
  obtain ⟨_, e⟩ := Option.ne_none_iff_exists'.1 n
  obtain ⟨_, _, k, -⟩ := run_in e
  exact (roomy_ok k).2.1.2.1.1.1.ne' z
theorem loaded_of {n} (draw : Draw theN) (h : ∀ δ, Replay theN n id δ ∧ Kept n δ ∧ Hand n δ) : Loaded theN n :=
  have ⟨a, b, c, d, e, f⟩ := base_of
  ⟨a, b, c, d, e, f, plainN, boundsZ, draw, rfl, fun δ => ⟨(h δ).1, (h δ).2.1, (h δ).2.2,
    late_of (h δ).1 draw fun _ _ => funext₂ fun _ _ => (run_none rfl ..).trans (run_none rfl ..).symm⟩⟩
end ByteValidator
#print axioms ByteValidator.loaded_of
