import SatTimeSpace.Background.Programs
/-!
# The tactic `pt`

Where the paper says that something is "computed in time q^O(1)", the formal proof says `by pt`. The
tactic proves `PolyTime f`, `Small f` or `PolyPred f` by taking the body of `f` apart. At each symbol it
tries the hypotheses in the context and the lemmas marked `@[pt]`. It only finds proofs, which the
kernel checks like any others.
-/
namespace SatTimeSpace.PolyTimeTactic

open Lean Meta Elab Tactic

/-- The marked lemmas, by the property that they prove and the outermost symbol of the function. -/
initialize lemmas : SimplePersistentEnvExtension (Name × Name) (NameMap (Array Name)) ←
  let add := fun (table : NameMap (Array Name)) ((key, name) : Name × Name) =>
    table.insert key ((table.getD key #[]).push name)
  registerSimplePersistentEnvExtension {
    addEntryFn := add
    addImportedFn := fun modules => modules.foldl (fun table new => new.foldl add table) {} }

def outermostSymbol (body : Expr) : MetaM Name := do
  match body.getAppFn with
  | .const name _ => return name
  | .forallE .. => return `forall
  | .proj type i _ => return type ++ (getStructureFields (← getEnv) type)[i]!
  | _ => return .anonymous

/-- Which of the three properties a statement is about. -/
def property? (statement : Expr) : Option Name :=
  if statement.isAppOfArity ``PolyTime 5 then some ``PolyTime
  else if statement.isAppOfArity ``Small 3 then some ``Small
  else if statement.isAppOfArity ``PolyPred 3 then some ``PolyPred
  else none

initialize registerBuiltinAttribute {
  name := `pt
  descr := "closure lemma for the tactic pt"
  add := fun name _ _ => MetaM.run' do
    forallTelescope (← getConstInfo name).type fun _ conclusion => do
      let some property := property? conclusion
        | throwError "pt: the conclusion is not PolyTime, Small or PolyPred"
      let .lam _ _ body _ := conclusion.appArg!
        | throwError "pt: the function is not of the form fun x => .."
      let key := property ++ (← outermostSymbol body)
      modifyEnv fun env => lemmas.addEntry env (key, name) }

/-- Evaluate projections of explicit pairs. -/
partial def normalize (body : Expr) : MetaM Expr := do
  let body ← whnfCore body
  for (projection, i) in [(``Prod.fst, 2), (``Prod.snd, 3)] do
    if body.isAppOfArity projection 3 then
      let pair ← normalize body.appArg!
      if pair.isAppOfArity ``Prod.mk 4 then return ← normalize (pair.getArg! i)
  return body

/-- Write a function in the form `fun x => ..`. -/
def asLambda (f : Expr) : MetaM Expr := do
  if f.isLambda then return f
  let .forallE name domain _ _ ← whnf (← inferType f) | return f
  return .lam name domain (mkApp f (.bvar 0)) .default

/-- Prove the goal, or return the subgoals at which the first attempt got stuck. -/
partial def prove (goal : MVarId) : MetaM (List MVarId) := goal.withContext do
  if ← goal.isAssigned then return []
  let statement ← whnfR (← instantiateMVars (← goal.getType))
  let some property := property? statement | return [goal]
  let f ← lambdaBoundedTelescope (← asLambda statement.appArg!) 1 fun x body => do
    mkLambdaFVars x (← normalize body)
  let goal ← goal.replaceTargetDefEq (mkApp statement.appFn! f)
  let body := f.bindingBody!
  let byTerm (term : MetaM Expr) : MetaM (List MVarId) := do
    withReducibleAndInstances (goal.apply (← term))
  let byLemma (name : Name) := byTerm (mkConstWithFreshMVarLevels name)
  if !body.hasLooseBVars then return ← byLemma (property ++ `const)
  if body.isBVar && property == ``PolyTime then return ← byLemma `SatTimeSpace.PolyTime.id
  if ← withReducible goal.assumptionCore then return []
  -- A hypothesis about the same function is applied to the arguments that it has here.
  let mut attempts : Array (MetaM (List MVarId)) := #[]
  for hypothesis in ← getLCtx do
    if hypothesis.isImplementationDetail then continue
    let claim ← whnfR (← instantiateMVars hypothesis.type)
    let some known := property? claim | continue
    let call := (← asLambda claim.appArg!).bindingBody!.headBeta
    unless call.isApp && call.getAppFn == body.getAppFn &&
      call.getAppNumArgs == body.getAppNumArgs do continue
    let proof ← if known == property then pure hypothesis.toExpr
      else if known == ``Small && property == ``PolyTime then
        mkAppM `SatTimeSpace.Small.pt #[hypothesis.toExpr]
      else continue
    let arity := (call.getAppArgs.filter (·.hasLooseBVars)).size
    if arity == 1 && call.appArg!.isBVar then
      attempts := attempts.push (byTerm (mkAppM (property ++ `comp) #[proof]))
    else
      attempts := attempts.push (byTerm (pure proof))
      if arity == 2 || arity == 3 then
        attempts := attempts.push <| byTerm <| withReducible <|
          mkAppM (property ++ Name.mkSimple s!"comp{arity}") #[proof]
  -- Then come the marked lemmas. A small number is in particular computed in polynomial time.
  let table := lemmas.getState (← getEnv)
  let symbol ← outermostSymbol body
  for name in table.getD (property ++ symbol) #[] do attempts := attempts.push (byLemma name)
  if property == ``PolyTime && !table.contains (property ++ symbol) &&
      table.contains (``Small ++ symbol) then
    attempts := attempts.push (byLemma `SatTimeSpace.Small.pt)
  let start ← saveState
  let mut firstFailure : Option (Meta.SavedState × List MVarId) := none
  for attempt in attempts do
    let result ← try some <$> attempt catch _ => pure none
    if let some subgoals := result then
      let mut stuck := []
      for subgoal in subgoals do stuck := stuck ++ (← prove subgoal)
      if stuck.isEmpty then return []
      if firstFailure.isNone then firstFailure := some (← saveState, stuck)
    start.restore
  match firstFailure with
  | some (state, stuck) => state.restore; return stuck
  | none => return [goal]

elab "pt" : tactic => do replaceMainGoal (← prove (← getMainGoal))

end SatTimeSpace.PolyTimeTactic
