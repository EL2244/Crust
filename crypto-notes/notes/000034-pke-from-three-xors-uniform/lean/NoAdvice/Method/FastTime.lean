import Foundations.PolyTime.Calculus.Tactic

/-! # A faster `ptime`

Hybrid arguments ask for computability in contexts with many variables of large types. There `ptime` spends its time on
reading the same context again and on proving the same side conditions again. After `open Fast` it follows the same
rules in the same order, but remembers both. -/

namespace NoAdvice.Fast
open Lean Meta Elab Tactic Pke.Unif Pke.Unif.Tactic

/-- Terms that have been simplified, and goals that have been solved. -/
structure Memory where
  simple : Std.HashMap Expr Expr := {}
  solved : Std.HashMap Expr Expr := {}

/-- Reduces applied abstractions and projections of constructors. -/
partial def simplify (env : Environment) (e : Expr) : StateM (Std.HashMap Expr Expr) Expr := do
  if e.isAtomic then return e
  if let some r := (← get)[e]? then return r
  let field? (x : Expr) (i : Nat) : Option Expr := do
    let .ctorInfo c ← env.find? (← x.getAppFn.constName?) | none
    x.getAppArgs[c.numParams + i]?
  let r ← match e with
    | .lam _ d b _ => pure (e.updateLambdaE! (← simplify env d) (← simplify env b))
    | .forallE _ d b _ => pure (e.updateForallE! (← simplify env d) (← simplify env b))
    | .mdata _ x => simplify env x
    | .proj _ i x => do let x ← simplify env x; pure ((field? x i).getD (e.updateProj! x))
    | .app .. => do
      let f ← simplify env e.getAppFn
      let args ← e.getAppArgs.mapM (simplify env)
      if f.isLambda || f.isApp then simplify env (f.beta args) else
      let projected : Option Expr := do
        let info ← env.getProjectionFnInfo? (← f.constName?)
        guard !info.fromClass
        return (← field? (← args[info.numParams]?) info.i).beta (args.extract (info.numParams + 1))
      match projected with
      | some x => simplify env x
      | none => pure (mkAppN f args)
    | _ => pure e
  let r := (← get)[r]?.getD r
  modify fun known => (known.insert e r).insert r r
  return r

/-- Replaces `x.1` by `x`, where x is the bound variable k. Fails if x occurs in another way. -/
partial def dropProjection (e : Expr) (k : Nat) : StateT (Std.HashMap (Expr × Nat) Expr) Option Expr := do
  if e.looseBVarRange ≤ k then return e
  if let some r := (← get)[(e, k)]? then return r
  let r ← match e with
    | .app f x =>
      if x == .bvar k && (f.isAppOfArity ``Sigma.fst 2 || f.isAppOfArity ``Subtype.val 2) then pure x
      else do let x ← dropProjection x k; pure (.app (← dropProjection f k) x)
    | .proj _ i x => if x == .bvar k && i == 0 then pure x else e.updateProj! <$> dropProjection x k
    | .lam _ d b _ => pure (e.updateLambdaE! (← dropProjection d k) (← dropProjection b (k + 1)))
    | .forallE _ d b _ => pure (e.updateForallE! (← dropProjection d k) (← dropProjection b (k + 1)))
    | .letE _ _ v b _ => dropProjection (b.instantiate1 v) k
    | .mdata _ x => dropProjection x k
    | _ => failure
  modify (·.insert (e, k) r)
  return r

/-- Fills in those instance arguments of a rule that unification has left open. -/
def findInstances (args : Array Expr) (kinds : Array BinderInfo) : MetaM Unit := do
  for (m, kind) in args.zip kinds do
    if kind.isInstImplicit && !(← m.mvarId!.isAssigned) then m.mvarId!.assign (← synthInstance (← inferType m))

/-- The number of variables and conditions of a context. -/
partial def depth (e : Expr) : Nat := if e.isAppOf ``ext || e.isAppOf ``sub then depth (e.getArg! 1) + 1 else 0

/-- Drops the last variable, or condition, of the context if it is unused. -/
def dropVariable? (g : MVarId) (t : Expr) (p : Name) (args : Array Expr) (pos : Nat) : MetaM (Option MVarId) := do
  let e := args[pos]!
  unless depth e > 0 && (← getEnv).contains (p ++ `pull) do return none
  let base := e.getArg! 0
  let mut rest := (args.set! 0 base).set! pos (e.getArg! 1)
  for i in (List.range args.size).reverse do
    if i == 0 || i == pos then continue
    let a := args[i]!
    let ty ← if a.isLambda then pure a else whnfR (← inferType a)
    unless ty.isBinding do continue
    unless ← withReducible (isDefEq ty.bindingDomain! args[0]!) do continue
    let some b := (dropProjection (if a.isLambda then a.bindingBody! else .app a (.bvar 0)) 0).run' {} | return none
    rest := rest.set! i (.lam `a base b .default)
  observing? do
    let h ← mkFreshExprSyntheticOpaqueMVar (mkAppN t.getAppFn rest)
    let isExt := e.isAppOf ``ext
    let code := mkAppN (← mkConstWithFreshMVarLevels (if isExt then ``ptree_ext else ``ptree_sub)) e.getAppArgs
    let φ := mkApp2 (if isExt then .const ``Sigma.fst [0, 0] else .const ``Subtype.val [1]) base (e.getArg! 2)
    let pull ← mkConstWithFreshMVarLevels (p ++ `pull)
    let (ms, kinds, concl) ← forallMetaTelescope (← inferType pull)
    for (m, x) in (ms.extract (ms.size - 3)).zip #[h, φ, code] do
      guard (← isDefEq (← inferType m) (← inferType x))
      m.mvarId!.assign x
    if ← ms.anyM fun m => return !(← m.mvarId!.isAssigned) then guard (← isDefEq concl t)
    findInstances ms kinds
    g.assign (mkAppN pull ms)
    return h.mvarId!

/-- Looks for the goal among the hypotheses with the same predicate and an equally long context. -/
def byFact (g : MVarId) (t : Expr) : MetaM Bool := do
  let some (p, args, pos) ← goal? t | return (← observing? g.assumption).isSome
  (← getLCtx).anyM fun d => do
    let fact := (← instantiateMVars d.type).cleanupAnnotations.headBeta
    unless !d.isImplementationDetail && fact.isAppOfArity p args.size && depth (fact.getArg! pos) == depth args[pos]! do
      return false
    unless ← isDefEq t fact do return false
    g.assign d.toExpr
    return true

/-- One step of `ptime`, after which `next` treats the new goals. -/
def attempt (rules : Array Rule) (g : MVarId) (t : Expr) (next : List MVarId → MetaM (List MVarId)) :
    MetaM (List MVarId) := do
  let some (p, args, pos) ← goal? t | return [g]
  let some f ← subject t | return [g]
  let .lam _ dom body _ := f | return [g]
  let named (c : Name) (tr : TransparencyMode := .instances) : MetaM (Option (List MVarId)) := do
    if (← getEnv).contains c then tryApply g (← mkConstWithFreshMVarLevels c) tr else return none
  if !body.hasLooseBVars then
    if let some gs ← named (p ++ `const) then return ← next gs
  for r in rules do
    if r.pred == p && r.hasVars && r.head == key p f then
      if let some gs ← useFact? g t p dom args[pos]! (← r.proof) (asIs := true) then return ← next gs
  -- these require nothing but listings, which may be available in this context and not below it
  if isMap p then
    let inner := body.bindingBody!
    if inner == .bvar 0 then
      if let some gs ← named (p ++ `id) then return ← next gs
    if !inner.hasLooseBVar 0 then
      if let some gs ← named (p ++ `fixed) then return ← next gs
  if body.isAppOf ``Finset.univ then
    if let some gs ← named `Pke.Unif.PTime.univ then return ← next gs
  if let some h ← dropVariable? g t p args pos then return ← next [h]
  if let .letE _ _ v b _ := body then
    let i := args.findIdx? (· == f) |>.getD (args.size - 1)
    let t' := mkAppN t.getAppFn (args.set! i (.lam `a dom (b.instantiate1 v) .default))
    return ← next [← g.replaceTargetDefEq t']
  if isMap p then
    let inner := body.bindingBody!
    if inner.isLambda then
      if let some gs ← named (p ++ `lam) .default then return ← next gs
  if p == ``PTime && body.isLambda then
    if let some gs ← named `Pke.Unif.PTime.lam .default then return ← next gs
  -- unfold type abbreviations
  let f ← lambdaBoundedTelescope f 1 fun xs b => do
    let .const c _ := b.getAppFn | return f
    unless (← isReducible c) && !(← isProjectionFn c) && (← isType b) do return f
    mkLambdaFVars xs (← whnfR b)
  if p == ``PTime then
    if let some gs ← sigma? g t args[pos]! f then return ← next gs
  let k := key p f
  for r in rules do
    if r.pred == p && (r.head == k || r.head == .anonymous) then
      if let some gs ← tryApply g (← r.proof) .instances then return ← next gs
  for r in rules do
    if r.pred == p && r.head == k && k != `Pke.Bits.Idx then
      if let some gs ← tryApply g (← r.proof) .default then return ← next gs
  for r in rules do
    if r.pred == p && r.head == k && r.hasVars then
      if let some gs ← useFact? g t p dom args[pos]! (← r.proof) then return ← next gs
  if let some gs ← splitMatch? g t p f then return ← next gs
  if p == ``PDec && body.isForall then
    for c in [``PDec.imp, ``PDec.dimp, `Pke.Unif.PDec.all] do
      if let some gs ← named c then return ← next gs
  if p == ``Bounded then
    if let some gs ← named `Pke.Unif.Listed.bounded then return ← next gs
  if p == ``PBound then
    for c in [``PBound.add, ``PBound.mul, ``PBound.pow] do
      if let some gs ← named c then return ← next gs
    -- the user handles a power whose exponent varies, since computing it would require this very bound
    if body.isAppOfArity ``HPow.hPow 6 && body.appArg!.hasLooseBVars then return [g]
    if let some gs ← named `Pke.Unif.PTime.pbound then return ← next gs
  let inner := if isMap p then body.bindingBody! else body
  if inner.isApp && (p == ``PTime || isMap p && !inner.appArg!.hasLooseBVar 0) then
    let r ← observing? do
      let c ← mkConstWithFreshMVarLevels (p ++ `app)
      let (ms, bis, concl) ← forallMetaTelescope (← inferType c)
      let n := ms.size
      let fn := Expr.lam `a dom (if isMap p then body.updateLambdaE! body.bindingDomain! inner.appFn! else inner.appFn!)
        .default
      let arg := Expr.lam `a dom (if isMap p then inner.appArg!.lowerLooseBVars 1 1 else inner.appArg!) .default
      unless ← isDefEq (concl.getArg! pos) args[pos]! <&&> isDefEq (← inferType ms[n - 3]!) (← inferType arg) <&&>
        isDefEq ms[n - 3]! arg <&&> isDefEq (← inferType ms[n - 4]!) (← inferType fn) <&&>
        isDefEq ms[n - 4]! fn do failure
      unless ← isDefEq concl t do failure
      findInstances ms bis
      g.assign (mkAppN c ms)
      return [ms[n - 2]!.mvarId!, ms[n - 1]!.mvarId!]
    if let some gs := r then return ← next gs
  -- a map coming from a hypothesis or a rule, applied to a second map
  if isMap p && inner.isApp && !inner.appFn!.hasLooseBVar 0 && inner.appArg! != .bvar 0 then
    let r ← observing? do
      let fn ← Term.TermElabM.run' <| Term.exprToSyntax (.lam `a dom (inner.appFn!.lowerLooseBVars 1 1) .default)
      let arg ← Term.TermElabM.run' <|
        Term.exprToSyntax (.lam `a dom (body.updateLambdaE! body.bindingDomain! inner.appArg!) .default)
      let (gs, _) ← runTactic g (← `(tactic| apply $(mkIdent (p ++ `comp)) (g := $fn) (f := $arg)))
      return gs
    if let some gs := r then return ← next gs
  if ← opaquePred g (byFact g t) then return []
  -- a table not given in the form of a function
  if p == ``PTime then
    let isFun ← lambdaTelescope f (cleanupAnnotations := false) fun _ b => return (← whnf (← inferType b)).isForall
    if isFun && body.getAppFn.isConst then
      let r ← observing? do
        let some gs ← named `Pke.Unif.PTime.lam .default | failure
        next gs
      if let some gs := r then return gs
  return [g]

partial def solve (memory : IO.Ref Memory) (rules : Array Rule) (seen : List Expr) (g : MVarId) : MetaM (List MVarId) :=
  g.withContext do
    let env ← getEnv
    let simple (t : Expr) : IO Expr := memory.modifyGet fun ⟨known, solved⟩ =>
      let (t, known) := simplify env t known
      (t, ⟨known, solved⟩)
    let mut t ← simple (← instantiateMVars (← g.getType))
    let isMatch (c : Name) := isMatcherCore env c || isCasesOnRecursor env c
    if (t.find? fun x => x.isProj || x.constName?.any isMatch).isSome then t ← simple (← tidy t)
    if let some proof := (← memory.get).solved[t]? then
      if ← proof.mvarId!.isAssigned then g.assign proof; return []
    if seen.contains t then throwError "ptime: no rule for{indentExpr t}"
    let g' := (← mkFreshExprSyntheticOpaqueMVar t (← g.getTag)).mvarId!
    g.assign (.mvar g')
    let open' ← if ← withReducibleAndInstances (byFact g' t) then pure [] else
      attempt rules g' t fun gs => return (← gs.mapM (solve memory rules (t :: seen))).flatten
    if open'.isEmpty then memory.modify fun ⟨known, solved⟩ => ⟨known, solved.insert t (.mvar g')⟩
    return open'

scoped elab_rules : tactic
  | `(tactic| ptime $[[$ts,*]]?) => withMainContext do
    let mut rules : Array Rule := #[]
    for t in (ts.map (·.getElems)).getD #[] do
      let proof : MetaM Expr ← match ← (if t.raw.isIdent then Term.resolveId? t else pure none) with
        | some (.const c _) => pure (mkConstWithFreshMVarLevels c)
        | _ => do let e ← Tactic.elabTerm t none; pure (pure e)
      if let some r ← mkRule proof then rules := rules.push r
    for d in ← getLCtx do
      if !d.isImplementationDetail && (← isProp d.type) then
        if let some r ← mkRule (pure d.toExpr) then
          if r.hasVars || (← instantiateMVars d.type).isForall then rules := rules.push r
    for c in ← labelled `ptime do
      if let some r ← mkRule (mkConstWithFreshMVarLevels c) then rules := rules.push r
    liftMetaTactic (solve (← IO.mkRef {}) rules [])

end NoAdvice.Fast
