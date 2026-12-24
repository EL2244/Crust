import Mathlib

/-! # Teaching `positivity` a lemma

After the command `positivity_lemma f_nonneg`, where `f_nonneg` concludes `0 ≤ f …` or `0 < f …`, the tactic `positivity`
applies that lemma to terms of the form `f …`. -/

namespace Shared

open Lean Meta Elab Command Mathlib.Meta.Positivity

/-- The extension of `positivity` that applies one lemma, and proves its hypotheses by `assumption` or `positivity`. -/
def positivityByLemma (name : Name) : PositivityExt where
  eval {_ _} _ order e := do
    let lem ← mkConstWithFreshMVarLevels name
    let (args, binders, conclusion) ← forallMetaTelescope (← inferType lem)
    guard (← withReducibleAndInstances (isDefEq conclusion.appArg! e))
    for arg in args, binder in binders do
      let goal := arg.mvarId!
      unless ← goal.isAssigned do
        if binder.isInstImplicit then goal.inferInstance else goal.assumption <|> positivity goal
    let proof ← instantiateMVars (mkAppN lem args)
    match (dependent := true) order with
    | some _ => return if conclusion.isAppOf ``LT.lt then .positive proof else .nonnegative proof
    | none => return .none

/-- Lets `positivity` use these lemmas, each of which concludes `0 ≤ f …` or `0 < f …`. -/
elab "positivity_lemma " lemmas:(colGt ident)+ : command => do
  for lem in lemmas do
    let name ← liftCoreM (realizeGlobalConstNoOverloadWithInfo lem)
    let term := (← getConstInfo name).type.getForallBody.appArg!
    let holes : Array Term := Array.replicate term.getAppNumArgs (← `(_))
    let pattern ← `(@$(mkCIdent term.getAppFn.constName!) $holes*)
    elabCommand (← `(@[positivity $pattern:term] def $(mkIdent (`_root_ ++ name ++ `extension)) : PositivityExt :=
      positivityByLemma $(quote name)))

end Shared
