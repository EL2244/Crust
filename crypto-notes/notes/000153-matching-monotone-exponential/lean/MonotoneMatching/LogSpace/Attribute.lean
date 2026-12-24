import Mathlib

/-! # The list of rules for the tactic `logspace` -/

/-- The rules that the tactic `logspace` applies. -/
register_label_attr logspace

open Lean Meta Elab Tactic in
/-- Applies the first hypothesis or `logspace` rule that matches the goal, without unfolding definitions. -/
elab "apply_logspace_rule" : tactic => liftMetaTactic fun goal => do
  for rule in (← getLocalHyps) ++ (← (← labelled `logspace).mapM mkConstWithFreshMVarLevels) do
    if let some goals ← observing? (withReducible (goal.apply rule)) then return goals
  throwError "no rule applies"
