import Shared.Complexity.Computability.Terms
import Shared.Complexity.PolyTime.Calculus.Tactic

/-!
# The tactic `computable`

It works as `ptime` does, on goals `CTime`, `CDec` and `CListed`, with the rules tagged `@[computable]`. It also uses every
rule of `ptime` that has no variable of an infinite type: the premises of the rule are computed first, and are then
handed to it as its input.
-/

namespace Complexity.Tactic.Unbounded

open Lean Meta Elab Tactic

/-- The predicates of the two calculi. -/
def pairs : List (Name × Name) := [(``CTime, ``PTime), (``CDec, ``PDec), (``CListed, ``Listed)]

/-- The statement `t` with the predicate `p` and the code `e`. -/
def restate (t : Expr) (p : Name) (e : Expr) : Expr :=
  mkAppN (.const p t.getAppFn.constLevels!) (t.getAppArgs.set! 1 e)

/-- The family of trees that a statement says is computed. -/
partial def treeOf (t : Expr) : MetaM Expr := do
  if t.isAppOf ``PTree || t.isAppOf ``CTree then return t.appArg!
  let some t ← withTransparency .default (unfoldDefinition? t) | failure
  treeOf t.headBeta

/-- Reduces a premise of a rule of `ptime` to statements that some value is computed from the code `e'`. -/
partial def premises (rules : Array Rule) (e' : Expr) (g : MVarId) : MetaM (List MVarId) := do
  let t ← tidy (← g.getType)
  let g ← g.replaceTargetDefEq t
  let some (p, args, pos) ← goal? t | failure
  let through (c : Expr) : MetaM (Option (List MVarId)) := observing? do
    let some gs ← tryApply g c .instances | failure
    return (← (gs.filter (· != e'.mvarId!)).mapM (premises rules e')).flatten
  let named (c : Name) : MetaM (List MVarId) := do
    let some gs ← through (← mkConstWithFreshMVarLevels c) | failure
    return gs
  if args[pos]! != e' then
    unless (p == ``PTime || p == ``PDec) && args[pos]!.isAppOf ``ext do failure
    return ← named (p ++ `of_table)
  if pairs.any (·.2 == p) then return [g]
  if (← getEnv).contains (p ++ `const) then
    if let some gs ← observing? (named (p ++ `const)) then return gs
  if p == ``PBound then return ← named ``PTime.pbound
  for r in rules do
    if r.pred == p then
      if let some gs ← through (← r.proof) then return gs
  if p == ``Bounded then return ← named ``Listed.bounded
  failure

/-- Applies a step of `ptime` to the goal, with a code that consists of the values that the step needs. -/
def lift? (rules : Array Rule) (g : MVarId) (t : Expr) (p : Name)
    (apply : MVarId → Expr → Expr → MetaM (Option (List MVarId))) : MetaM (Option (List MVarId)) := observing? do
  let α := t.getArg! 0
  let e := t.getArg! 1
  let rule (c : Name) (xs : Array Expr) := mkAppN (.const c t.getAppFn.constLevels!) (#[α] ++ xs)
  let e' ← mkFreshExprSyntheticOpaqueMVar (← inferType e)
  let t' := restate t (pairs.lookup p).get! e'
  let main ← mkFreshExprSyntheticOpaqueMVar t'
  let some gs ← apply main.mvarId! t' e' | failure
  let gs ← (gs.filter (· != e'.mvarId!)).filterM fun g => return !(← fillInst g)
  let gs := (← gs.mapM (premises rules e')).flatten
  let mut code := Expr.lam `a α (.const ``Tree.nil []) .default
  let mut proof := rule ``CTree.const #[e, .const ``Tree.nil []]
  let mut parts : List (MVarId × Expr × Expr) := []
  let mut goals : List MVarId := []
  for h in gs.reverse do
    let s ← instantiateMVars (← h.getType)
    let s' := restate s (pairs.find? (·.2 == s.getAppFn.constName!)).get!.1 e
    if ← withReducible (isDefEq s' t) then failure
    let x ← treeOf s'
    let new ← mkFreshExprSyntheticOpaqueMVar s'
    proof := rule ``CTree.node #[e, x, code, new, proof]
    parts := (h, x, code) :: parts
    goals := new.mvarId! :: goals
    code := .lam `a α (mkApp2 (.const ``Tree.node []) (x.beta #[.bvar 0]) (code.beta #[.bvar 0])) .default
  e'.mvarId!.assign code
  let mut rest := rule ``PTree.self #[code]
  for (h, x, y) in parts do
    h.assign (rule ``PTree.of_node_left #[code, x, y, rest])
    rest := rule ``PTree.of_node_right #[code, x, y, rest]
  g.assign (rule ``CTree.lift #[e, code, ← treeOf t, proof, main])
  return goals

/-- A point of the parameters with the code `e'`, whose last `n` variables or conditions are left undetermined. -/
partial def point (e a : Expr) (known : List (Expr × Expr × Expr)) (e' : Expr) (n : Nat) :
    MetaM (Expr × Expr × List MVarId) := do
  if n == 0 then
    let some (_, x, proof) ← known.findM? fun k => withReducibleAndInstances (isDefEq k.1 e') | failure
    return (x, ← mkAppM ``PTree.ctree #[proof], [])
  let lctx := (← getLCtx).erase a.fvarId!
  let (x, proof, gs) ← point e a known (e'.getArg! 1) (n - 1)
  if e'.isAppOf ``ext then
    let i ← unknown a ((e'.getArg! 2).beta #[x])
    let goal ← mkAppOptM ``CTime #[none, e, ← mkLambdaFVars #[a] ((e'.getArg! 2).beta #[x]),
      ← mkLambdaFVars #[a] ((e'.getArg! 3).beta #[x]), ← mkLambdaFVars #[a] i]
    let h ← mkFreshExprMVarAt lctx (← getLocalInstances) goal .syntheticOpaque
    let y ← mkAppOptM ``Sigma.mk #[none, e'.getArg! 2, x, i]
    let ty ← mkAppM ``CTree #[e, ← mkLambdaFVars #[a] (.app e' y)]
    return (y, ← mkExpectedTypeHint (← mkAppM ``CTree.node #[proof, h]) ty, h.mvarId! :: gs)
  else
    let h ← mkFreshExprMVarAt lctx (← getLocalInstances) (← mkForallFVars #[a] ((e'.getArg! 2).beta #[x]))
    let y ← mkAppOptM ``Subtype.mk #[none, e'.getArg! 2, x, some (.app h a)]
    let ty ← mkAppM ``CTree #[e, ← mkLambdaFVars #[a] (.app e' y)]
    return (y, ← mkExpectedTypeHint proof ty, h.mvarId! :: gs)

/-- Applies a fact about parameters with additional variables, instantiating these by computed values. -/
def useFact? (g : MVarId) (t : Expr) (p : Name) (dom e fact : Expr) (asIs := false) :
    MetaM (Option (List MVarId)) := do
  let some (_, args, pos) ← goal? (← instantiateMVars (← inferType fact)) | return none
  let mut depth := 0
  let mut e' := args[pos]!
  while e'.isAppOf ``ext || e'.isAppOf ``sub do
    unless asIs do depth := depth + 1
    e' := if asIs then dom else e'.getArg! 1
    let r ← observing? <| withLocalDeclD `a dom fun a => do
      let known ← prefixes a e a (← mkAppOptM ``PTree.self #[none, e])
      let (y, proof, gs) ← Unbounded.point e a known args[pos]! depth
      let pulled ← mkAppM (p ++ `along) #[fact, ← mkLambdaFVars #[a] y, proof]
      unless ← withReducibleAndInstances (isDefEq (← tidy (← inferType pulled)) t) do failure
      g.assign pulled
      let gs ← gs.filterM fun g => return !(← g.isAssigned)
      if ← gs.anyM fun g => return (← instantiateMVars (← g.getType)).hasExprMVar then failure
      return gs
    if r.isSome then return r
  return none

/-- Looks the last argument up in a computed table. -/
def app? (g : MVarId) (t dom body : Expr) : MetaM (Option (List MVarId)) := observing? do
  let c ← mkConstWithFreshMVarLevels ``CTime.app
  let (ms, bis, concl) ← forallMetaTelescope (← inferType c)
  let n := ms.size
  let fn := Expr.lam `a dom body.appFn! .default
  let arg := Expr.lam `a dom body.appArg! .default
  unless ← isDefEq (concl.getArg! 1) (t.getArg! 1) <&&> isDefEq (← inferType ms[n - 3]!) (← inferType arg) <&&>
    isDefEq ms[n - 3]! arg <&&> isDefEq (← inferType ms[n - 4]!) (← inferType fn) <&&>
    isDefEq ms[n - 4]! fn <&&> isDefEq concl t do failure
  for (m, bi) in ms.zip bis do
    if bi.isInstImplicit && !(← m.mvarId!.isAssigned) then m.mvarId!.assign (← synthInstance (← inferType m))
  g.assign (mkAppN c ms)
  return [ms[n - 2]!.mvarId!, ms[n - 1]!.mvarId!]

/-- Reduces a goal by the first attempt that works, and then the resulting goals. A goal for which no attempt works is
returned. -/
partial def step (own bounded : Array Rule) (seen : List Expr) (g : MVarId) : MetaM (List MVarId) := g.withContext do
  let t ← tidy (← g.getType)
  let g ← g.replaceTargetDefEq t
  if seen.contains t then throwError "computable: no rule for{indentExpr t}"
  let next (gs : List MVarId) : MetaM (List MVarId) := return (← gs.mapM (step own bounded (t :: seen))).flatten
  if (← observing? (withReducibleAndInstances g.assumption)).isSome then return []
  let some (p, args, pos) ← goal? t | return [g]
  let some q := pairs.lookup p | return [g]
  let some f ← subject t | return [g]
  let .lam _ dom body _ := f | return [g]
  let named (c : Name) (tr : TransparencyMode := .instances) : MetaM (Option (List MVarId)) := do
    if (← getEnv).contains c then tryApply g (← mkConstWithFreshMVarLevels c) tr else return none
  if !body.hasLooseBVars then
    if let some gs ← named (p ++ `const) then return ← next gs
  for r in own do
    if r.pred == p && r.hasVars && r.head == key p f then
      if let some gs ← Unbounded.useFact? g t p dom args[pos]! (← r.proof) (asIs := true) then return ← next gs
  if let some h ← weaken? g t p args pos then return ← next [h]
  if let .letE _ _ v b _ := body then
    let i := args.findIdx? (· == f) |>.getD (args.size - 1)
    return ← next [← g.replaceTargetDefEq (mkAppN t.getAppFn (args.set! i (.lam `a dom (b.instantiate1 v) .default)))]
  if p == ``CTime && body.isLambda then
    if let some gs ← named `Complexity.CTime.lam .default then return ← next gs
  let f ← lambdaBoundedTelescope f 1 fun xs b => do
    let .const c _ := b.getAppFn | return f
    unless (← isReducible c) && !(← isProjectionFn c) && (← isType b) do return f
    mkLambdaFVars xs (← whnfR b)
  if p == ``CTime then
    if let some gs ← lift? bounded g t p fun g t e => sigma? g t e f then return ← next gs
  let k := key p f
  for r in own do
    if r.pred == p && r.head == k && r.hasVars then
      if let some gs ← Unbounded.useFact? g t p dom args[pos]! (← r.proof) then return ← next gs
  for tr in [TransparencyMode.instances, .default] do
    for r in own do
      if r.pred == p && (r.head == k || r.head == .anonymous && tr == .instances) then
        if let some gs ← tryApply g (← r.proof) tr then return ← next gs
    for r in bounded do
      if r.pred == q && r.head == k then
        if let some gs ← lift? bounded g t p fun g _ _ => do tryApply g (← r.proof) tr then return ← next gs
  if let some gs ← splitMatch? g t p f then return ← next gs
  if p == ``CDec && body.isForall then
    for c in [`Complexity.CDec.imp, ``CDec.dimp, `Complexity.CDec.all] do
      if let some gs ← named c then return ← next gs
  if p == ``CTime && body.isApp then
    if let some gs ← Unbounded.app? g t dom body then return ← next gs
  if (← observing? (opaquePred g g.assumption)).isSome then return []
  return [g]

/-- Turns a fact `TuringComputable f`, `PolyTime f`, `IsDecidable A` or `PolyDecidable A` into one about a further variable. -/
def openFact (e h : Expr) : MetaM Expr := do
  let t := (← instantiateMVars (← inferType h)).cleanupAnnotations
  let .const c _ := t.getAppFn | return h
  unless t.isApp do return h
  let c := c ++ if t.appArg!.isAppOf ``Set.ofPred then `asRule' else `asRule
  unless (← getEnv).contains c do return h
  let r ← mkAppM c #[h, e]
  mkExpectedTypeHint r (← tidy (← inferType r))

/-- Proves `TuringComputable f` or `IsDecidable A` from the shape of `f` or `A`. Hypotheses of these forms are used, and so
are the facts and rules in `computable [r₁, …]`. Definitions have to be unfolded first. Unsolved goals are returned. -/
syntax (name := computableTac) "computable" (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| computable $[[$ts,*]]?) => withMainContext do
    let t := (← instantiateMVars (← getMainTarget)).cleanupAnnotations
    if t.isAppOf `Complexity.TuringComputable then
      evalTactic (← `(tactic| refine $(mkIdent `Complexity.CTime.computable) ?_))
    if t.isAppOf `Complexity.IsDecidable then
      evalTactic (← `(tactic| refine $(mkIdent `Complexity.CDec.isDecidable) ?_))
    let some (_, args, pos) ← goal? (← tidy (← getMainTarget)) | throwError "computable: not a goal of this tactic"
    let mut e := args[pos]!
    while e.isAppOf ``ext || e.isAppOf ``sub do e := e.getArg! 1
    let mut own : Array Rule := #[]
    let mut bounded : Array Rule := #[]
    for t in (ts.map (·.getElems)).getD #[] do
      let proof : MetaM Expr ← match ← (if t.raw.isIdent then Term.resolveId? t else pure none) with
        | some (.const c _) => pure (do openFact e (← mkConstWithFreshMVarLevels c))
        | _ => do let h ← Tactic.elabTerm t none; pure (openFact e h)
      if let some r ← mkRule proof then own := own.push r
    for d in ← getLCtx do
      if !d.isImplementationDetail && (← isProp d.type) then
        if let some r ← mkRule (openFact e d.toExpr) then
          if r.hasVars || (← instantiateMVars d.type).isForall then own := own.push r
    for c in ← labelled `computable do
      if let some r ← mkRule (mkConstWithFreshMVarLevels c) then own := own.push r
    for c in ← labelled `ptime do
      if let some r ← mkRule (mkConstWithFreshMVarLevels c) then bounded := bounded.push r
    liftMetaTactic fun g => do
      let before ← getMVars (← g.getType)
      let gs ← Unbounded.step own bounded [] g
      for _ in [0:2] do
        for m in ← getMVars (.mvar g) do
          unless before.contains m do discard <| fillInst m
        for m in gs do discard <| fillInst m
      gs.filterM fun g => return !(← g.isAssigned)

end Complexity.Tactic.Unbounded
