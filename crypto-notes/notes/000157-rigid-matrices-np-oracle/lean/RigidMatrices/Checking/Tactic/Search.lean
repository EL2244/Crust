import RigidMatrices.Checking.Tactic.Attribute
import RigidMatrices.Checking.Tactic.Fallback
import RigidMatrices.Checking.Tactic.SideConditions

/-!
# The tactic `checkable`

It follows the shape of a formula and applies one rule at each node. Nothing here has to be trusted, since the kernel
checks the proofs that it finds. `set_option trace.Meta.debug true` shows the search.
-/

namespace RigidMatrices.Tactic

open Lean Meta Elab Tactic

/-- One node of the search. It tries a hypothesis about this very context, then a smaller context, then the rules as
they stand, then the rules adapted, and then the fallbacks. As a last resort it applies a rule whose guards fail. -/
def judge (prove : Expr → SearchM Expr) (shape : Shape) (t : Expr) : SearchM (Option Expr) := do
  let named (c : Name) := useNamed prove shape t c
  if (t.getArg! shape.subject).hasExprMVar then return none
  if let some i := shape.output then
    unless (t.getArg! i).eta.getAppFn.isMVar do
      if let some h ← withReducible (findLocalDeclWithType? t) then return mkFVar h
      return ← useNamed prove shape t `mono (strict := false)
  let f ← withLocalDeclD `γ (t.getArg! 0) fun x => do
    mkLambdaFVars #[x] (← simplifyHead ((t.getArg! shape.subject).beta #[x]))
  let (t, b) := (setArg t shape.subject f, f.bindingBody!)
  let first (rules : List Rule) (adapt strict : Bool) :=
    rules.findSomeM? fun r => useRule prove shape t r.proof #[] adapt strict
  let (facts, general) := ((← rulesFor shape.name b).filter (·.arity == b.getAppNumArgs)).partition (·.fact)
  let own ← facts.filterM fun r => withNewMCtxDepth do
    let (_, _, found) ← forallMetaTelescope (← statement (← r.proof))
    withReducible (isDefEq ((← whnfR found).getArg! 0) (t.getArg! 0))
  if let some h ← first own true true then return h
  if let some h ← weaken prove shape t (shape.name == ``Reads && isComponent b) then return h
  if shape.name == ``Reads && b.isBVar then return ← named `id
  if !b.hasLooseBVars && (shape.output.isNone || general.isEmpty) then
    if let some h ← named `const then return h
  if shape.name == ``HasExponent then if let some h ← named `zero then return h
  if let some h ← first general false true then return h
  if let some h ← first (facts ++ general) true true then return h
  if let some h ← fallback prove shape t then return h
  if shape.isGuard then return none
  [false, true].findSomeM? fun adapt => first (facts ++ general) adapt false

/-- Proves `t`, and leaves to the user what it cannot do. -/
partial def prove (t : Expr) : SearchM Expr := withReader (fun s => { s with depth := s.depth + 1 }) do
  let t := (← instantiateMVars t).cleanupAnnotations
  trace[Meta.debug] "{(← read).depth} ⊢ {t}"
  if let some proof := (← get).proved[t]? then return proof
  if (← read).depth > 300 || (← read).pending.contains t || (← get).failed.contains t then return ← leave t
  let size := (← get).left.size
  let proof ← forallTelescope t fun xs goal => do
    let goal ← whnfR goal
    let some shape := shape? goal | return none
    withReader (fun s => if shape.size then { s with pending := t :: s.pending, depth := s.depth + 8 } else s) do
      some <$> mkLambdaFVars xs (← (← judge prove shape goal).getDM (leave goal))
  let proof ← proof.getDM do (← sideCondition? t).getDM (leave t)
  if t.hasExprMVar then return proof
  if (← get).left.size == size then
    let proof ← instantiateMVars proof
    modify fun p => { p with proved := p.proved.insert t proof }
    return proof
  if (← read).pending.isEmpty && (shape? t).any (·.size) then modify fun p => { p with failed := p.failed.insert t }
  return proof

/-- Files the named rules and definitions, and then the hypotheses. -/
def Search.start (names : Array Name) : MetaM Search := do
  let mut s : Search := {}
  for c in names do
    if ← isProp (← getConstInfo c).type then s ← s.add (mkConstWithFreshMVarLevels c)
    else s := { s with unfold := s.unfold.insert c }
  for h in ← getLocalHyps do
    let type ← statement h
    s ← s.add (pure h)
    if type.isAppOf ``HasExponent || type.isAppOf ``Logarithmic then
      s ← s.add (mkAppM (type.getAppFn.constName ++ `atMost) #[h])
  return s

/-- `checkable` proves goals about verifiers (`Checks`, `Reads`, `Guessable` and their abbreviations) and about sizes,
by following the shape of the formula. It uses the hypotheses and the rules tagged `@[checkable]`. In
`checkable [t₁, …]` each term is a further rule, an equation, or a definition to unfold. What it cannot prove is left as
goals. -/
syntax (name := checkableTactic) "checkable" (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| checkable $[[$terms,*]]?) => focus do
    let mut names ← labelled `checkable
    for term in (terms.map (·.getElems)).getD #[] do
      match ← withMainContext (if term.raw.isIdent then observing? (Term.resolveId? term) else pure none) with
      | some (some (.const c _)) => names := names.push c
      | _ => evalTactic (← `(tactic| have given := $term))
    let goal ← getMainGoal
    goal.withContext <| withOptions (synthInstance.maxSize.set · 4000) do
      let (proof, progress) ← ((prove (← goal.getType)).run (← Search.start names)).run {}
      goal.assign proof
      let unknowns ← progress.left.flatMapM fun g => do getMVarsNoDelayed (← g.getType)
      replaceMainGoal (progress.left ++ unknowns).toList.eraseDups

end RigidMatrices.Tactic
