import MerklePuzzles.Cost.Attribute
import MerklePuzzles.Cost.Local

/-!
# The tactic `locality`

It proves `Local fun N x => e` by following the formula `e`. It uses the hypotheses and the lemmas marked `@[locality]`,
it unfolds this project's definitions where no lemma applies, and it leaves the subformulas that it cannot handle as
goals. A fact may be a rule, such as `Local u → Local v → Local fun N x => u N x + v N x`, or may say that one operation
is local, such as `Local fun N (p : A N × B N) => g N p.1 p.2`.
-/

open Lean Meta Elab Tactic

namespace MerklePuzzles.Locality

/-- Reduce `let`, `match` on tuples and projections of pairs, at the head of a formula. -/
partial def normalize (e : Expr) : MetaM Expr := do
  let project (i : Nat) (p : Expr) : MetaM Expr := do
    let p ← normalize p
    if p.isAppOfArity ``Prod.mk 4 then normalize (p.getArg! (2 + i))
    else mkAppM (if i = 0 then ``Prod.fst else ``Prod.snd) #[p]
  let again (head : Expr) (args : Array Expr) : MetaM Expr :=
    if head.isLambda && !args.isEmpty then normalize (head.beta args) else pure (mkAppN head args)
  let e ← whnfCore e
  let args := e.getAppArgs
  match e.getAppFn with
  | .proj ``Prod i p => again (← project i p) args
  | .const ``Prod.fst _ => if args.size < 3 then pure e else again (← project 0 args[2]!) (args.extract 3 args.size)
  | .const ``Prod.snd _ => if args.size < 3 then pure e else again (← project 1 args[2]!) (args.extract 3 args.size)
  | _ => pure e

/-- Run `k N x e` on a claim `Local fun N x => e`. -/
def withFormula {α} (claim : Expr) (k : Expr → Expr → Expr → MetaM α) : MetaM α :=
  withLocalDeclD `N (mkConst ``Nat) fun N => withLocalDeclD `x ((claim.getArg! 2).beta #[N]) fun x => do
    k N x (← normalize (claim.appArg!.beta #[N, x]))

/-- The head symbol of a formula and its number of arguments. -/
def key (e : Expr) : Name × Nat :=
  match e.getAppFn with
  | .const c _ => (c, e.getAppNumArgs)
  | .fvar v => (v.name, e.getAppNumArgs)
  | .forallE .. => (`forall, 0)
  | _ => (.anonymous, 0)

abbrev Facts := Array ((Name × Nat) × Expr)

def facts : MetaM Facts := do
  let lemmas ← (← labelled `locality).mapM fun c => mkConstWithFreshMVarLevels c
  (lemmas ++ (← getLocalHyps)).reverse.filterMapM fun h => do
    forallTelescope (← instantiateMVars (← inferType h)) fun _ claim => do
      let claim := claim.cleanupAnnotations
      if claim.isAppOf ``Local then withFormula claim fun _ _ e => pure (some (key e, h)) else pure none

/-- A tuple of unknowns. -/
partial def unknown (type : Expr) : MetaM Expr := do
  let type ← whnfCore type
  if type.isAppOfArity ``Prod 2 then mkAppM ``Prod.mk #[← unknown (type.getArg! 0), ← unknown (type.getArg! 1)]
  else mkFreshExprMVar type

/-- Apply a lemma, some of whose arguments are given by name. -/
def applyWith (goal : MVarId) (rule : Name) (given : List (Name × Expr)) : MetaM (List MVarId) := do
  let rule ← mkConstWithFreshMVarLevels rule
  let (args, infos, claim) ← forallMetaTelescope (← inferType rule)
  let names := (← inferType rule).getForallBinderNames.toArray
  for (name, value) in given do
    guard (← withDefault <| isDefEq args[names.idxOf name]! value)
  guard (← withDefault <| isDefEq claim (← goal.getType))
  synthAppInstances `locality goal args infos false false
  goal.assign (mkAppN rule args)
  (args.toList.map (·.mvarId!)).filterM fun m => return !(← m.isAssigned)

/-- Use a fact that one operation is local, by finding its argument in the formula. -/
def applyOperation (goal : MVarId) (fact : Expr) : MetaM (List MVarId) := do
  let (args, infos, claim) ← forallMetaTelescope (← instantiateMVars (← inferType fact))
  let claim := claim.cleanupAnnotations
  guard !(claim.getArg! 2).eta.isMVar
  let argument ← withFormula (← goal.getType') fun N x e => do
    let p ← unknown ((claim.getArg! 2).beta #[N])
    let pattern ← Meta.transform (claim.appArg!.beta #[N, p]) (post := fun e => do
      if e.isAppOf ``Prod.fst || e.isAppOf ``Prod.snd then return .done (← normalize e) else return .done e)
    guard (← isDefEq (← normalize pattern) e)
    let p ← instantiateMVars p
    guard !p.hasExprMVar
    mkLambdaFVars #[N, x] p
  synthAppInstances `locality goal args infos false false
  let rest ← (args.toList.map (·.mvarId!)).filterM fun m => return !(← m.isAssigned)
  let claim ← instantiateMVars claim
  let h :: goals ← applyWith goal ``Local.comp [(`Y, claim.getArg! 2), (`Z, claim.getArg! 3),
    (`X, (← goal.getType').getArg! 2), (`g, claim.appArg!), (`f, argument)] | failure
  guard (← withDefault <| isDefEq (.mvar h) (mkAppN fact args))
  return goals ++ rest

/-- The ways to take one step, in the order in which they are tried. -/
def steps (facts : Facts) (goal : MVarId) (claim : Expr) : MetaM (Array (MetaM (List MVarId))) :=
  withFormula claim fun N x e => do
    let restate (e : Expr) : MetaM Expr := return mkApp claim.appFn! (← mkLambdaFVars #[N, x] e)
    let types := [(`X, claim.getArg! 2)]
    let family (type : Expr) : MetaM Expr := do mkLambdaFVars #[N] (← Core.betaReduce type)
    let tidy ← restate e
    if e == x then return #[applyWith goal ``Local.id types]
    if e.isLambda && !e.eta.isLambda then
      let reduced ← restate e.eta
      return #[do return [← goal.replaceTargetDefEq reduced]]
    let mut steps : Array (MetaM (List MVarId)) := #[]
    if !e.containsFVar x.fvarId! && (← whnfR (← inferType e)).isConstOf ``Nat then
      steps := steps.push (applyWith goal ``Local.param (types ++ [(`m, ← mkLambdaFVars #[N] e)]))
    for (k, fact) in facts do
      if k == key e then
        steps := steps.push do (← goal.replaceTargetDefEq tidy).apply fact { synthAssignedInstances := false }
        steps := steps.push (applyOperation goal fact)
    if e.isLambda then
      let .forallE _ J Y _ ← whnfD (← inferType e) | return steps
      steps := steps.push <| applyWith goal ``Local.table
        (types ++ [(`J, ← family J), (`Y, ← family Y), (`f, tidy.appArg!)])
    if let .app table j := e then
      if let .forallE _ J Y _ ← whnfD (← inferType table) then
        let Y ← Core.betaReduce Y
        let arity := (← inferType e.getAppFn).getForallBinderNames.length
        let known := facts.any fun (k, _) => k.1 == (key e).1 && k.2 < e.getAppNumArgs
        if !Y.hasLooseBVars && (known || e.getAppFn == x || (e.getAppFn.isConst && arity < e.getAppNumArgs)) then
          steps := steps.push <| applyWith goal ``Local.app (types ++ [(`J, ← family J), (`Y, ← family Y),
            (`f, ← mkLambdaFVars #[N, x] table), (`j, ← mkLambdaFVars #[N, x] j)])
    if (`MerklePuzzles).isPrefixOf (key e).1 || [``id, ``Function.comp].contains (key e).1 then
      if let some e ← withDefault (unfoldDefinition? e) then
        let unfolded ← restate e
        steps := steps.push do return [← goal.replaceTargetDefEq unfolded]
    return steps

partial def solve (facts : Facts) (goal : MVarId) : MetaM (List MVarId) := goal.withContext <| withIncRecDepth do
  let claim := (← instantiateMVars (← goal.getType)).cleanupAnnotations
  unless claim.isAppOf ``Local do return [goal]
  for step in ← steps facts goal claim do
    if let some goals ← observing? (withReducibleAndInstances step) then
      return ← goals.flatMapM (solve facts)
  return [← goal.replaceTargetDefEq (← withFormula claim fun N x e =>
    return mkApp claim.appFn! (← mkLambdaFVars #[N, x] e))]

/-- Prove that a formula is local. -/
elab "locality" : tactic => liftMetaTactic fun goal => do solve (← facts) goal

end MerklePuzzles.Locality
