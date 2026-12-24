import OneWayHelp.Machines.Calculus

/-!
# The tactic `oracletime`

It proves `OTime`, `OPPT` and `Offers` by following the shape of the program, and hands whatever does not use an oracle
to `polytime`. A term *uses an oracle* if it mentions the head of a hypothesis of one of these three kinds. An argument
that uses an oracle is computed first, and so is the value of a `let`. A function whose arguments can be listed is
tabulated.
-/

namespace OneWayHelp.Tactic
open Lean Meta Elab Lean.Elab.Tactic Complexity Complexity.Tactic

/-- The predicates that involve an oracle. -/
def isRelative (p : Name) : Bool := p == ``OTime || p == ``OPPT || p == `OneWayHelp.Offers

/-- The head of a term, or of the structure of which the term is a field. -/
partial def oracleOf (x : Expr) : MetaM Name := do
  match x.getAppFn with
  | .fvar v => return v.name
  | .const c _ =>
    let some info ← getProjectionFnInfo? c | return c
    if info.fromClass || x.getAppNumArgs ≤ info.numParams then return c
    oracleOf (x.getArg! info.numParams)
  | _ => return .anonymous

/-- Whether a term mentions one of the oracles. -/
def usesOracle (oracles : Array Name) (x : Expr) : Bool :=
  Option.isSome <| x.find? fun
    | .fvar v => oracles.contains v.name
    | .const c _ => oracles.contains c
    | _ => false

/-- Whether a type is a type of functions, or a product with such a factor. It is then seldom listable. -/
partial def hasFunction (ty : Expr) : MetaM Bool := do
  let ty ← whnfR ty
  if ty.isAppOf ``Prod then ty.getAppArgs.anyM hasFunction else return ty.isForall

/-- Computes the subterm `x` of `body` first, if `prove` can, and returns the goal in which it is a new variable. -/
def computeFirst? (prove : MVarId → MetaM (List MVarId)) (g : MVarId) (t e a body x : Expr) : MetaM (Option MVarId) :=
  observing? do
    let lctx := (← getLCtx).erase a.fvarId!
    let goal (ty : Expr) : MetaM Expr := do mkFreshExprMVarAt lctx (← getLocalInstances) ty .syntheticOpaque
    let hx ← goal (← mkAppM ``OTime #[e, ← mkLambdaFVars #[a] x, t.appArg!])
    unless (← prove hx.mvarId!).isEmpty do failure
    let rest ← withLocalDeclD `y (← inferType x) fun y => do
      let b ← kabstract body x
      unless b.hasLooseBVars do failure
      mkLambdaFVars #[a, y] (b.instantiate1 y)
    check rest
    let rule ← mkAppM (if t.isAppOf ``OTime then ``OTime.bind else ``OPPT.after) #[hx, rest]
    let h ← goal (← whnfR (← inferType rule)).bindingDomain!
    unless ← isDefEq (← inferType (.app rule h)) t do failure
    g.assign (.app rule h)
    return h.mvarId!

/-- Tries the arguments of `x` that use an oracle, and then their arguments, but does not look inside laws. -/
partial def firstArgument? (oracles : Array Name) (attempt : Expr → MetaM (Option MVarId)) (x : Expr) :
    MetaM (Option MVarId) := do
  for y in x.getAppArgs do
    unless usesOracle oracles y do continue
    if (← inferType y).headBeta.isAppOf ``Law then continue
    if let some h ← attempt y then return some h
    if let some h ← firstArgument? oracles attempt y then return some h
  return none

/-- Solves a goal as far as possible, and returns the goals that are left. -/
partial def follow (s : Search) (oracles : Array Name) (tabulate : Bool) (g : MVarId) : MetaM (List MVarId) :=
    g.withContext do
  if ← g.isAssigned then return []
  let t ← tidy (← g.getType)
  let g ← g.replaceTargetDefEq t
  if (← observing? (withReducibleAndInstances g.assumption)).isSome then return []
  let some (p, args, pos) ← goal? t | return [g]
  unless isRelative p do return ← Complexity.Tactic.solve s [] g
  let some f ← subject t | return [g]
  let .lam _ dom body _ := f | return [g]
  let e := args[pos]!
  let next (gs : List MVarId) : MetaM (List MVarId) := return (← gs.mapM (follow s oracles tabulate)).flatten
  let named (c : Name) : MetaM (Option (List MVarId)) := do tryApply g (← mkConstWithFreshMVarLevels c) .default
  let table : MetaM (Option MVarId) := observing? do
    let some [listed, entry] ← named ``oTime_lam | failure
    unless (← next [listed]).isEmpty do failure
    return entry
  if p == ``OTime && !usesOracle oracles body then
    if let some gs ← named ``PTime.oTime then return ← next gs
  let rules := (s.rules ++ s.others).filter fun r => r.pred == p && r.head == key p f
  for r in rules do
    if r.hasVars then
      if let some gs ← useFact? g t p dom e (← r.proof) (asIs := true) then return ← next gs
  if let some h ← weaken? g t p args pos then return ← next [h]
  if p == ``OTime && body.isLambda then
    let some h ← table | return [g]
    return ← next [h]
  if let .letE _ _ v b _ := body then
    let r ← withLocalDeclD `a dom fun a =>
      computeFirst? (follow s oracles tabulate) g t e a ((b.instantiate1 v).instantiate1 a) (v.instantiate1 a)
    if let some h := r then return ← next [h]
    return ← next [← g.replaceTargetDefEq (withSubject t f (.lam `a dom (b.instantiate1 v) .default))]
  let r ← withLocalDeclD `a dom fun a =>
    firstArgument? oracles (computeFirst? (follow s oracles tabulate) g t e a (body.instantiate1 a))
      (body.instantiate1 a)
  if let some h := r then return ← next [h]
  for r in rules do
    if r.hasVars then
      if let some gs ← useFact? g t p dom e (← r.proof) then return ← next gs
    else if let some gs ← tryApply g (← r.proof) .instances then return ← next gs
  for r in rules do
    if let some gs ← tryApply g (← r.proof) .default then return ← next gs
  -- an entry of a table that a subroutine returns
  if p == ``OTime && body.isApp && (!rules.isEmpty || body.getAppFn.isFVar) then
    let r ← withLocalDeclD `a dom fun a =>
      computeFirst? (follow s oracles false) g t e a (body.instantiate1 a) (body.instantiate1 a).appFn!
    if let some h := r then return ← next [h]
  if let some f' ← lambdaBoundedTelescope f 1 fun xs b => do (← unfoldHead? s b).mapM (mkLambdaFVars xs ·) then
    return ← next [← g.replaceTargetDefEq (withSubject t f f')]
  if p == ``OTime && tabulate && body.getAppFn.isFVar then
    let small ← lambdaBoundedTelescope f 1 fun _ b => do
      let .forallE _ domain _ _ ← whnfR (← inferType b) | return false
      return !(← hasFunction domain)
    if small then
      if let some h ← table then return ← next [h]
  return [g]

/-- `oracletime [t₁, …]` uses the terms in brackets, the hypotheses and the theorems tagged `ptime` or `polytime`.
Unsolved goals are returned. -/
syntax (name := oracletimeTac) "oracletime" (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| oracletime $[[$ts,*]]?) => focus <| withMainContext do
    let some (_, args, pos) ← goal? (← tidy (← getMainTarget)) | throwError "oracletime: not a goal about running time"
    let mut e := args[pos]!
    while e.isAppOf ``Complexity.ext || e.isAppOf ``Complexity.sub do e := e.getArg! 1
    let mut rules : Array Rule := #[]
    let mut others : Array Rule := #[]
    let mut unfold : Array Name := #[]
    let mut oracles : Array Name := #[]
    for t in (ts.map (·.getElems)).getD #[] do
      let proof : MetaM Expr ← match ← (if t.raw.isIdent then observing? (Term.resolveId? t) else pure none) with
        | some (some (.const c _)) => unfold := unfold.push c; pure (mkConstWithFreshMVarLevels c)
        | _ => do let x ← Lean.Elab.Tactic.elabTerm t none; pure (pure x)
      if let some r ← callRule? e (← proof) then rules := rules.push r
      else if let some r ← mkRule proof then rules := rules.push r
    for d in ← getLCtx do
      if !d.isImplementationDetail && (← isProp d.type) then
        if let some r ← callRule? e d.toExpr then rules := rules.push r
        else if let some r ← mkRule (pure d.toExpr) then
          if isRelative r.pred then
            if let some f ← subject (← tidy d.type) then oracles := oracles.push (← oracleOf f.bindingBody!)
            else oracles := oracles.push r.head
          if r.hasVars || (← instantiateMVars d.type).isForall then rules := rules.push r
    for c in ← labelled `polytime do
      if let some r ← callRule? e (← mkConstWithFreshMVarLevels c) then rules := rules.push r
      else if let some r ← mkRule (mkConstWithFreshMVarLevels c) then others := others.push r
    for c in ← labelled `ptime do
      if let some r ← mkRule (mkConstWithFreshMVarLevels c) then rules := rules.push r
    let s : Search := { rules, others, unfold }
    let used := oracles
    liftMetaTactic fun g => do
      let before ← getMVars (← g.getType)
      let gs ← follow s used true g
      for _ in [0:2] do
        for m in ← getMVars (.mvar g) do
          unless before.contains m do discard <| fillInst m
        for m in gs do discard <| fillInst m
      gs.filterM fun g => return !(← g.isAssigned)

end OneWayHelp.Tactic
