import Foundations.PolyTime.Calculus.Basic

/-! The tactic `ptime`. Guided by the shape of a family of values, predicates or types, it applies the rules
tagged `@[ptime]`, the hypotheses, and the rules for constants, unused variables, tabulation and look-up.
Goals have the form `P e x₁ … xₙ`, where the first argument is the type of parameters and the first
explicit argument is their code.
The tactic looks up by name the rules declared after it, so renaming one of them requires the same change
in this file: `P.pull`, `P.const`, `P.app`, `P.sumCases`, `P.optionCases`; for the predicates `UAffine` and
`UProj` on maps, `P.id`, `P.fixed`, `P.lam`, `P.comp`; and `PTime.univ`, `PTime.lam`, `PDec.all`,
`Listed.bounded`, `PTime.pbound`, `Bits.Idx`. -/

namespace Pke.Unif.Tactic

open Lean Meta Elab Tactic

/-- Splits a goal into its predicate, its arguments, and the position of the first explicit argument, which is
the code of the parameters. -/
def goal? (t : Expr) : MetaM (Option (Name × Array Expr × Nat)) := do
  let .const p _ := t.getAppFn | return none
  let args := t.getAppArgs
  let info ← getFunInfoNArgs t.getAppFn args.size
  let some i := info.paramInfo.findIdx? (·.isExplicit) | return none
  let .forallE _ _ b _ ← whnfR (← inferType args[i]!) | return none
  return if b.isConstOf ``Tree then some (p, args, i) else none

/-- The predicates about families of maps `fun a x => …` whose input `x` the computation has no access to. -/
def isMap (p : Name) : Bool := p == `Pke.Unif.UAffine || p == `Pke.Unif.UProj

/-- The family a goal is about, namely the explicit argument that comes next after the code. -/
def subject (t : Expr) : MetaM (Option Expr) := do
  let info ← getFunInfoNArgs t.getAppFn t.getAppNumArgs
  let explicit := (t.getAppArgs.zip info.paramInfo).filter (·.2.isExplicit)
  let some (f, _) := explicit[1]? | return none
  let n := if isMap t.getAppFn.constName! then 2 else 1
  return some (← forallBoundedTelescope (← inferType f) (some n) fun xs _ => mkLambdaFVars xs (f.beta xs))

/-- The symbol at the head of a family's body. -/
def key (p : Name) (f : Expr) : Name :=
  let body (f : Expr) := if let .lam _ _ b _ := f.consumeMData then b else f
  match (if isMap p then body (body f) else body f).consumeMData.getAppFn with
  | .const c _ => c
  | .fvar x => x.name
  | .forallE .. => `_forall
  | .lam .. => `_lam
  | .proj s i _ => s.mkNum i
  | _ => .anonymous

/-- A rule, together with its predicate and the symbol at the head of its conclusion; if that symbol is
anonymous, the rule is tried everywhere. -/
structure Rule where
  pred : Name
  head : Name
  proof : MetaM Expr
  /-- whether the rule is a fact about parameters with additional variables, which computed values may replace -/
  hasVars : Bool

/-- Turns a proof into a rule, provided its conclusion has the form of a goal of the tactic. -/
def mkRule (proof : MetaM Expr) : MetaM (Option Rule) := withNewMCtxDepth do
  forallTelescope (← instantiateMVars (← inferType (← proof))) fun xs concl => do
    let concl ← instantiateMVars concl
    let some (p, args, pos) ← goal? concl | return none
    let some f ← subject concl | return none
    let k := key p f
    let open' := xs.isEmpty && (args[pos]!.isAppOf ``ext || args[pos]!.isAppOf ``sub)
    return some ⟨p, if xs.any (·.fvarId!.name == k) then .anonymous else k, proof, open'⟩

/-- The explicit ones among the arguments of a constant of the given type. -/
def explicitArgs : Expr → List Expr → List Expr
  | .forallE _ _ b info, a :: as => if info.isExplicit then a :: explicitArgs b as else explicitArgs b as
  | _, as => as

/-- The rule of a tagged theorem. Every call of the tactic does this for every such theorem, so it only looks at
the shape of the statement. -/
def taggedRule (env : Environment) (c : Name) : Option Rule := do
  let type := (← env.findConstVal? c).type
  let concl := type.getForallBody
  let p ← concl.getAppFn.constName?
  let code :: f :: _ := explicitArgs (← env.findConstVal? p).type concl.getAppArgs.toList | none
  return ⟨p, key p f, mkConstWithFreshMVarLevels c, !type.isForall && (code.isAppOf ``ext || code.isAppOf ``sub)⟩

/-- The rules for each head symbol, numbered in the order in which they are tried. -/
abbrev Rules := NameMap (List (Rule × Nat))

/-- Sorts rules by their head symbols. -/
def Rules.ofList (rules : List Rule) : Rules :=
  rules.zipIdx.reverse.foldl (fun m r => NameMap.insert m r.1.head (r :: (NameMap.find? m r.1.head).getD [])) {}

/-- The rules for the predicate `p` and the head symbol `k`. -/
def Rules.matching (rules : Rules) (p k : Name) : List (Rule × Nat) :=
  ((NameMap.find? rules k).getD []).filter (·.1.pred == p)

/-- Keeps the predicate of the goal and the listings folded during unification. -/
def opaquePred {α : Type} (g : MVarId) (x : MetaM α) : MetaM α := do
  let p := (← instantiateMVars (← g.getType)).getAppFn.constName
  let closed := [p, ``allOf, ``sorted]
  withCanUnfoldPred (fun cfg info => if closed.contains info.name then return false else canUnfoldDefault cfg info) x

/-- The goals remaining after applying `e`, provided the application succeeds and makes progress. -/
def tryApply (g : MVarId) (e : Expr) (tr : TransparencyMode) : MetaM (Option (List MVarId)) :=
  observing? do
    let gs ← opaquePred g <| withTransparency tr <|
      g.apply e { newGoals := .nonDependentOnly, synthAssignedInstances := false }
    let gs ← gs.filterM fun g => return !(← g.isAssigned)
    -- getting the same goal back does not count as progress
    if ← gs.anyM fun h => do withReducible (isDefEq (← h.getType) (← g.getType)) then failure
    return gs

/-- Drops the last variable (or condition) of the parameters when it is unused. -/
def weaken? (g : MVarId) (t : Expr) (p : Name) (args : Array Expr) (pos : Nat) :
    MetaM (Option MVarId) := do
  let e := args[pos]!
  let isExt := e.isAppOf ``ext
  unless isExt || e.isAppOf ``sub do return none
  let dom := args[0]!
  let base := e.getArg! 0
  let φ ← withLocalDeclD `p dom fun x => do
    mkLambdaFVars #[x] (← mkAppM (if isExt then ``Sigma.fst else ``Subtype.val) #[x])
  let rest ← args.mapIdxM fun i a => do
    if i == 0 then return some base
    if i == pos then return some (e.getArg! 1)
    let .forallE _ d _ _ ← whnfR (← inferType a) | return some a
    unless ← withReducible (isDefEq d dom) do return some a
    withLocalDeclD `p dom fun x => do
      let b ← kabstract (a.beta #[x]) (φ.beta #[x])
      return if b.containsFVar x.fvarId! then none else some (Expr.lam `a base b .default)
  let some rest := rest.mapM id | return none
  observing? do
    let c ← mkConstWithFreshMVarLevels p
    let t' := mkAppN c rest
    check t'
    let h ← mkFreshExprSyntheticOpaqueMVar (← instantiateMVars t')
    let hφ ← if isExt then mkAppOptM ``ptree_ext #[base, e.getArg! 1, e.getArg! 2, e.getArg! 3]
      else mkAppOptM ``ptree_sub #[base, e.getArg! 1, e.getArg! 2]
    let pull ← mkConstWithFreshMVarLevels (p ++ `pull)
    let (ms, _, concl) ← forallMetaTelescope (← inferType pull)
    let n := ms.size
    unless ← isDefEq (← inferType ms[n - 3]!) (← inferType h) <&&> isDefEq ms[n - 3]! h <&&> isDefEq ms[n - 2]! φ <&&>
      isDefEq (← inferType ms[n - 1]!) (← inferType hφ) <&&> isDefEq ms[n - 1]! hφ <&&> isDefEq concl t do failure
    g.assign (mkAppN pull ms)
    return h.mvarId!

/-- Reduces projections applied to constructors, and rewrites primitive projections as function applications. -/
def tidy (t : Expr) : MetaM Expr := do
  let t ← Core.betaReduce (← instantiateMVars t)
  Meta.transform t (post := fun e => do
    match e with
    | .mdata _ e => return .done e
    | .proj s i x =>
      if let some r ← projectCore? x i then return .done r
      let some info := getStructureInfo? (← getEnv) s | return .done e
      let some fn := info.getProjFn? i | return .done e
      let ty ← whnf (← inferType x)
      return .done (mkApp (mkAppN (.const fn ty.getAppFn.constLevels!) ty.getAppArgs) x)
    | .app .. =>
      let .const c _ := e.getAppFn | return .done e.headBeta
      if let .reduced r ← reduceMatcher? e then return .visit r.headBeta
      if isCasesOnRecursor (← getEnv) c then
        if let some r ← unfoldDefinition? e then
          if let some r ← reduceRecMatcher? r.headBeta then return .visit r.headBeta
      let some info ← getProjectionFnInfo? c | return .done e
      if info.fromClass || e.getAppNumArgs ≤ info.numParams then return .done e
      let x := e.getArg! info.numParams
      let some r ← projectCore? x info.i | return .done e
      return .done (r.beta (e.getAppArgs.extract (info.numParams + 1) e.getAppNumArgs))
    | _ => return .done e)

/-- The codes extended by the code `e`, each with the projection of `a` and a proof that it is computed. -/
partial def prefixes (a e x proof : Expr) : MetaM (List (Expr × Expr × Expr)) := do
  let isExt := e.isAppOf ``ext
  unless isExt || e.isAppOf ``sub do return [(e, x, proof)]
  let down ← mkAppOptM (if isExt then ``ptree_ext else ``ptree_sub) (e.getAppArgs.map some)
  let x' ← mkAppM (if isExt then ``Sigma.fst else ``Subtype.val) #[x]
  let proof' ← mkAppM ``PTree.pull #[down, ← mkLambdaFVars #[a] x, proof]
  return (e, x, proof) :: (← prefixes a (e.getArg! 1) x' proof')

/-- An undetermined value of type `ty` depending on `a`; pairs are split into their components. -/
partial def unknown (a ty : Expr) : MetaM Expr := do
  let ty ← whnfR ty
  match ty.getAppFnArgs with
  | (``Prod, #[l, r]) => mkAppM ``Prod.mk #[← unknown a l, ← unknown a r]
  | (``Sigma, #[l, r]) =>
    let x ← unknown a l
    mkAppOptM ``Sigma.mk #[l, r, x, ← unknown a (r.beta #[x])]
  | _ =>
    let lctx := (← getLCtx).erase a.fvarId!
    return .app (← mkFreshExprMVarAt lctx (← getLocalInstances) (← mkForallFVars #[a] ty)) a

/-- A point of the parameters with code `e'` whose last `n` variables or conditions are left undetermined. -/
partial def point (e a : Expr) (known : List (Expr × Expr × Expr)) (e' : Expr) (n : Nat) :
    MetaM (Expr × Expr × List MVarId) := do
  if n == 0 then
    let some (_, x, proof) ← known.findM? fun k => withReducibleAndInstances (isDefEq k.1 e') | failure
    return (x, proof, [])
  let lctx := (← getLCtx).erase a.fvarId!
  let (x, proof, gs) ← point e a known (e'.getArg! 1) (n - 1)
  if e'.isAppOf ``ext then
    let i ← unknown a ((e'.getArg! 2).beta #[x])
    let goal ← mkAppOptM ``PTime #[none, e, ← mkLambdaFVars #[a] ((e'.getArg! 2).beta #[x]),
      ← mkLambdaFVars #[a] ((e'.getArg! 3).beta #[x]), ← mkLambdaFVars #[a] i]
    let h ← mkFreshExprMVarAt lctx (← getLocalInstances) goal .syntheticOpaque
    let y ← mkAppOptM ``Sigma.mk #[none, e'.getArg! 2, x, i]
    let ty ← mkAppM ``PTree #[e, ← mkLambdaFVars #[a] (.app e' y)]
    return (y, ← mkExpectedTypeHint (← mkAppM ``PTree.node #[proof, h]) ty, h.mvarId! :: gs)
  else
    let h ← mkFreshExprMVarAt lctx (← getLocalInstances) (← mkForallFVars #[a] ((e'.getArg! 2).beta #[x]))
    let y ← mkAppOptM ``Subtype.mk #[none, e'.getArg! 2, x, some (.app h a)]
    let ty ← mkAppM ``PTree #[e, ← mkLambdaFVars #[a] (.app e' y)]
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
      let (y, proof, gs) ← point e a known args[pos]! depth
      let pulled ← mkAppM (p ++ `pull) #[fact, ← mkLambdaFVars #[a] y, proof]
      unless ← withReducibleAndInstances (isDefEq (← tidy (← inferType pulled)) t) do failure
      g.assign pulled
      let gs ← gs.filterM fun g => return !(← g.isAssigned)
      if ← gs.anyM fun g => return (← instantiateMVars (← g.getType)).hasExprMVar then failure
      return gs
    if r.isSome then return r
  return none

/-- Forms and projects dependent pairs at the level of codes, which avoids unifying the fibres. -/
def sigma? (g : MVarId) (t e f : Expr) : MetaM (Option (List MVarId)) :=
  observing? <| lambdaBoundedTelescope f 1 fun xs body => do
    let lctx := (← getLCtx).erase xs[0]!.fvarId!
    let goal (x : Expr) : MetaM Expr := do
      let ty ← mkAppOptM ``PTime #[none, e, ← mkLambdaFVars xs (← inferType x), none, ← mkLambdaFVars xs x]
      mkFreshExprMVarAt lctx (← getLocalInstances) ty .syntheticOpaque
    let (rule, parts) ← match body.getAppFnArgs with
      | (``Sigma.mk, #[_, _, x, y]) => pure (``PTree.node, #[x, y])
      | (``Sigma.fst, #[_, _, x]) => pure (``PTree.fst, #[x])
      | (``Sigma.snd, #[_, _, x]) => if x == xs[0]! then failure else pure (``PTree.snd, #[x])
      | _ => failure
    let hs ← parts.mapM goal
    let proof ← mkAppM rule hs
    unless ← isDefEq (← inferType proof) t do failure
    g.assign proof
    return hs.toList.map (·.mvarId!)

/-- The maximal subterms reached by descending through the constructors at the head of a term. -/
partial def leaves (d : Expr) : MetaM (List Expr) := do
  let some (c, args) ← constructorApp? d | return [d]
  return (← (args.extract c.numParams args.size).toList.mapM leaves).flatten

/-- Splits a match whose discriminant is a computed pair, option or sum. -/
def splitMatch? (g : MVarId) (t : Expr) (p : Name) (f : Expr) : MetaM (Option (List MVarId)) :=
  observing? <| lambdaBoundedTelescope f (if isMap p then 2 else 1) fun xs body => do
    let some m ← matchMatcherApp? body (alsoCasesOn := true) | failure
    let a := xs[0]!
    let i := t.getAppArgs.findIdx? (·.eta == f.eta) |>.getD (t.getAppNumArgs - 1)
    for d in (← m.discrs.toList.mapM leaves).flatten do
      if xs[1:].any (d.containsFVar ·.fvarId!) then continue
      let ty ← whnfR (← inferType d)
      unless [``Prod, ``Sigma, ``Sum, ``Option].any ty.isAppOf do continue
      let motive ← withLocalDeclD `s ty fun s => do
        mkLambdaFVars (#[a, s] ++ xs[1:]) ((← kabstract body d).instantiate1 s)
      check motive
      if ty.isAppOf ``Prod || ty.isAppOf ``Sigma then
        let fst ← mkProj' d 0
        let snd ← mkProj' d 1
        let mk := Expr.const (ty.getAppFn.constName! ++ `mk) ty.getAppFn.constLevels!
        let d' := mkAppN mk (ty.getAppArgs ++ #[fst, snd])
        let f' ← mkLambdaFVars #[a] (motive.beta #[a, d'])
        return [← g.replaceTargetDefEq (mkAppN t.getAppFn (t.getAppArgs.set! i f'))]
      let rule := if ty.isAppOf ``Sum then `sumCases else `optionCases
      let motive ← Term.TermElabM.run' (Term.exprToSyntax motive)
      let discr ← Term.TermElabM.run' (Term.exprToSyntax (← mkLambdaFVars #[a] d))
      let x := mkIdent (if ty.isAppOf ``Option then `o else `s)
      let (gs, _) ← runTactic g (← `(tactic| apply $(mkIdent (p ++ rule)) (f := $motive) ($x := $discr)))
      return gs
    failure
where mkProj' (d : Expr) (i : Nat) : MetaM Expr := do
  return .proj (← whnfR (← inferType d)).getAppFn.constName! i d

/-- Reduces a goal by the first attempt that works, then treats the resulting goals in the same way; if no
attempt works, the goal is returned. The attempts, in order: a hypothesis; a constant family; a fact about
precisely these parameters; the identity, a value independent of the input, the set of all elements;
dropping an unused last variable; `let`; tabulation; dependent pairs; the rules for the head symbol, up to
instances first and up to all definitions next; facts with additional variables; a match; implications
and quantifiers; bounds; look-up; composition of maps; a hypothesis up to definitions; a table not given
in the form of a function. -/
partial def step (rules : Rules) (seen : List Expr) (g : MVarId) : MetaM (List MVarId) := g.withContext do
  let t ← tidy (← g.getType)
  let g ← g.replaceTargetDefEq t
  if seen.contains t then throwError "ptime: no rule for{indentExpr t}"
  let next (gs : List MVarId) : MetaM (List MVarId) := return (← gs.mapM (step rules (t :: seen))).flatten
  if (← observing? (withReducibleAndInstances g.assumption)).isSome then return []
  let some (p, args, pos) ← goal? t | return [g]
  let some f ← subject t | return [g]
  let .lam _ dom body _ := f | return [g]
  let named (c : Name) (tr : TransparencyMode := .instances) : MetaM (Option (List MVarId)) := do
    if (← getEnv).contains c then tryApply g (← mkConstWithFreshMVarLevels c) tr else return none
  if !body.hasLooseBVars then
    if let some gs ← named (p ++ `const) then return ← next gs
  for (r, _) in rules.matching p (key p f) do
    if r.hasVars then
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
  if let some h ← weaken? g t p args pos then return ← next [h]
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
  let special := rules.matching p k
  let general := if k.isAnonymous then [] else rules.matching p .anonymous
  for (r, _) in special.merge general (·.2 ≤ ·.2) do
    if let some gs ← tryApply g (← r.proof) .instances then return ← next gs
  if k != `Pke.Bits.Idx then
    for (r, _) in special do
      if let some gs ← tryApply g (← r.proof) .default then return ← next gs
  for (r, _) in special do
    if r.hasVars then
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
      for (m, bi) in ms.zip bis do
        if bi.isInstImplicit && !(← m.mvarId!.isAssigned) then
          m.mvarId!.assign (← synthInstance (← inferType m))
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
  if (← observing? (opaquePred g g.assumption)).isSome then return []
  -- a table not given in the form of a function
  if p == ``PTime then
    let isFun ← lambdaTelescope f (cleanupAnnotations := false) fun _ b => return (← whnf (← inferType b)).isForall
    if isFun && body.getAppFn.isConst then
      let r ← observing? do
        let some gs ← named `Pke.Unif.PTime.lam .default | failure
        next gs
      if let some gs := r then return gs
  return [g]

/-- Synthesizes an instance that unification has left open. -/
def fillInst (m : MVarId) : MetaM Bool := m.withContext do
  if ← m.isAssignedOrDelayedAssigned then return true
  let ty ← instantiateMVars (← m.getType)
  if ty.hasExprMVar then return false
  if (← isClass? ty).isNone &&
    !(← forallTelescope ty fun _ b => return b.isAppOf ``DecidableEq || b.isAppOf ``DecidablePred) then return false
  let r ← observing? (forallTelescopeReducing ty fun xs b => do mkLambdaFVars xs (← synthInstance b))
  let some v := r | return false
  unless ← isDefEq (← inferType v) ty do return false
  m.assign v
  return true

/-- In `ptime [r₁, …]` the listed terms serve as additional rules, tried ahead of the tagged ones. Hypotheses
in the form of rules (implications or universal statements) are also applied. Unsolved goals are returned.

The shared library has a tactic of the same name for its own calculus. Where both are imported, this one is meant
when `Pke` or `Pke.Unif` is open, and it passes on the goals that are not its own. -/
syntax (name := ptimeTac) (priority := low) "ptime" (" [" term,* "]")? : tactic

@[tactic ptimeTac, inherit_doc ptimeTac]
def evalPtime : Lean.Elab.Tactic.Tactic := fun stx => withMainContext do
  let `(tactic| ptime $[[$ts,*]]?) := stx | throwUnsupportedSyntax
  if (← getEnv).contains `Complexity.Tactic.ptimeTac then
    if (← goal? (← tidy (← getMainTarget))).isNone then
      return ← evalTactic (stx.setKind `Complexity.Tactic.ptimeTac)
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
  let tagged := (← labelled `ptime).toList.filterMap (taggedRule (← getEnv))
  liftMetaTactic fun g => do
    let before ← getMVars (← g.getType)
    let gs ← step (Rules.ofList (rules.toList ++ tagged)) [] g
    for _ in [0:2] do
      for m in ← getMVars (.mvar g) do
        unless before.contains m do discard <| fillInst m
      for m in gs do discard <| fillInst m
    gs.filterM fun g => return !(← g.isAssigned)

end Tactic

attribute [scoped tactic_parser high + 1] Tactic.ptimeTac

end Unif

attribute [scoped tactic_parser high] Unif.Tactic.ptimeTac

end Pke
