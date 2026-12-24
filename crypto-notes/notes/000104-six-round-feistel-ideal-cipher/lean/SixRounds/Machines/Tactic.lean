import Mathlib

/-!
# The tactic `const_time`

It proves that a function `fun i x => …` is a fixed combination of basic operations, by following the function's text. It applies
a hypothesis, or a rule tagged `@[const_time]` for the symbol at the head. If there is none, it unfolds that symbol.
-/

/-- A `match` on an option, in the form for which there is a rule. -/
def SixRounds.onOption {α β : Type} (o : Option α) (g : Option α → β) : β := g o

namespace SixRounds.ConstTimeTactic
open Lean Meta Elab Tactic

/-- A rule for the tactic `const_time`. -/
register_label_attr const_time

/-- Enter the function `fun i x => body` that is the last argument of a goal. -/
def withBody {α : Type} (goal : Expr) (k : Array Expr → Expr → MetaM α) : MetaM α := do
  forallBoundedTelescope (← inferType goal.appArg!) (some 2) fun xs _ => k xs (goal.appArg!.beta xs).consumeMData

/-- The constant at the head of that body. -/
def head (goal : Expr) : MetaM (Option Name) := withBody goal fun _ body => return body.getAppFn.constName?

/-- Rewrite a body to which no rule applies. -/
def expand (body : Expr) : MetaM (Option Expr) := do
  let reduced ← whnfCore body
  if reduced != body then return reduced
  if let .proj s i x := body then return ← mkProjection x (getStructureFields (← getEnv) s)[i]!
  if let some m ← matchMatcherApp? body then
    let o := m.discrs[0]!
    return ← withLocalDeclD `o (← inferType o) fun v => do
      mkAppM ``onOption #[o, ← mkLambdaFVars #[v] { m with discrs := m.discrs.set! 0 v }.toExpr]
  if ← body.getAppFn.constName?.elim (pure true) isProjectionFn then return none
  unfoldDefinition? body

/-- Reduce a goal as far as possible, and return what is left. -/
partial def solve (rules : Array (Option Name × Name)) (g : MVarId) : MetaM (List MVarId) := do
  let (_, g) ← g.intros
  g.withContext do
  let goal ← Core.betaReduce (← instantiateMVars (← g.getType)).consumeMData
  let g ← g.replaceTargetDefEq goal
  if ← withReducibleAndInstances g.assumptionCore then return []
  let symbol ← head goal
  for (key, rule) in rules do
    if key.isNone || key == symbol then
      let attempt := do g.apply (← mkConstWithFreshMVarLevels rule) { synthAssignedInstances := false }
      if let some gs ← observing? (withReducibleAndInstances attempt) then return (← gs.mapM (solve rules)).flatten
  let some f ← withBody goal fun xs body => do (← expand body).mapM (mkLambdaFVars xs ·) | return [g]
  solve rules (← g.replaceTargetDefEq (.app goal.appFn! f))

/-- Prove `ConstTime A f` or `ConstTest A p` from the text of the function. -/
elab "const_time" : tactic => do
  let rules ← (← labelled `const_time).mapM fun rule => do
    forallTelescope (← getConstVal rule).type fun _ goal => return (← head goal, rule)
  let (general, special) := rules.partition (·.1.isNone)
  liftMetaTactic (solve (general ++ special))

end SixRounds.ConstTimeTactic
