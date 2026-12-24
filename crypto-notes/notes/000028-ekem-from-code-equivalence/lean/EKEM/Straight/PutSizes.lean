import Mathlib

/-! # Rewriting inside a cost

`put_sizes [...]` is like `simp only [...]`, but its proof states each rewriting step exactly as it was used. Otherwise
the kernel has to compare two slightly different forms of a whole cost, and it may try to do that by counting to 2⁴⁰. -/

namespace EKEM
open Lean Meta Elab Tactic

elab "put_sizes " "[" lemmas:Lean.Parser.Tactic.simpLemma,* "]" : tactic => withMainContext do
  let call ← `(tactic| simp -dsimp -implicitDefEqProofs only [$lemmas,*])
  let { ctx, .. } ← mkSimpContext call (eraseLocal := false)
  let post : Simp.Simproc := fun e => do
    let .visit r ← Simp.rewritePost false e | return .continue
    let proof ← mkExpectedTypeHint (← r.getProof) (← mkEq e r.expr)
    return .visit { r with proof? := some proof }
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  let (r, _) ← Simp.main target ctx (methods := { post })
  replaceMainGoal [← applySimpResultToTarget goal target r]

end EKEM
