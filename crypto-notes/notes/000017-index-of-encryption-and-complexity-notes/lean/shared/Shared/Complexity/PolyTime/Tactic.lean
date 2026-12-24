import Shared.Complexity.PolyTime.Facts
import Shared.Complexity.PolyTime.Calculus.Tagged

/-! The tactic `polytime`. It works as `ptime` does, and in addition it starts from `PolyTime` and `PolyDecidable`, calls
functions that are known to take polynomial time, unfolds definitions, takes structures apart, splits matches, and
tries a second rule when the first leaves goals open. -/

namespace Complexity.Tactic

open Lean Meta Elab Tactic

/-- What the search may use. -/
structure Search where
  /-- Rules and facts, in the order in which they are tried. -/
  rules : Array Rule
  /-- Rules that are tried when those leave goals open. -/
  others : Array Rule
  /-- Definitions that the user has asked to unfold. -/
  unfold : Array Name

/-- The goal `t` with its family `f` replaced by `f'`. -/
def withSubject (t f f' : Expr) : Expr :=
  let args := t.getAppArgs
  mkAppN t.getAppFn (args.set! (args.findIdx? (·.eta == f.eta) |>.getD (args.size - 1)) f')

/-- Whether `c` comes from core Lean or from Mathlib. -/
def isGeneral (c : Name) : MetaM Bool := do
  let env ← getEnv
  let some i := env.getModuleIdxFor? c | return false
  return [`Init, `Std, `Lean, `Mathlib, `Batteries].contains env.header.moduleNames[i.toNat]!.getRoot

/-- Unfolds the definition at the head of a term, unless it is recursive. Of the definitions of core Lean and Mathlib it
unfolds only abbreviations, a few plain ones, and those that the user has named. -/
def unfoldHead? (s : Search) (b : Expr) : MetaM (Option Expr) := do
  if b.isAppOfArity ``Membership.mem 5 then
    let set := b.getArg! 3
    unless (← whnfR (← inferType set)).isAppOf ``Set do return none
    let p ← whnf set
    return if p.isLambda then some (p.beta #[b.appArg!]) else none
  match b.getAppFn with
  | .fvar x => return (← x.getValue?).map (·.beta b.getAppArgs)
  | .letE _ _ v body _ => return some ((body.instantiate1 v).beta b.getAppArgs)
  | .const c _ =>
    if (← isMatcher c) || (← isProjectionFn c) || (← isRecursiveDefinition c) then return none
    let plain := [``id, ``Function.comp, ``Function.uncurry, ``Function.curry, ``Function.const, ``Prod.map, ``Prod.swap,
      ``Function.Injective, ``Function.Surjective, ``Function.Bijective, ``ExistsUnique, ``Sum.map, ``Sum.swap,
      ``Pairwise, ``Set.Pairwise, ``hammingDist, ``hammingNorm, ``Matrix.vandermonde, ``Matrix.IsDiag,
      ``Matrix.BlockTriangular, ``FreeGroup.invRev]
    unless s.unfold.contains c || plain.contains c || (← isReducible c) || !(← isGeneral c) do return none
    unfoldDefinition? b
  | _ => return none

/-- The map `φ`, if the code of the type of `x` is `Coded.comap φ _`, applied to `x`. -/
def fieldsOf? (x : Expr) : MetaM (Option Expr) := observing? do
  let inst ← synthInstance (← mkAppM ``Coded #[← inferType x])
  let some inst ← whnfUntil inst ``Coded.comap | failure
  let r ← tidy (inst.appFn!.appArg!.beta #[x])
  let .const c _ := r.getAppFn | return r
  if (← isGeneral c) || (← isProjectionFn c) then return r
  tidy ((← unfoldDefinition? r).getD r)

/-- The goal that `x`, a term in the parameter `a`, is computed. -/
def mkGoal (e a x : Expr) : MetaM Expr := do
  let ty ← mkAppOptM ``PTime #[none, e, ← mkLambdaFVars #[a] (← inferType x), none, ← mkLambdaFVars #[a] x]
  mkFreshExprMVarAt ((← getLCtx).erase a.fvarId!) (← getLocalInstances) ty .syntheticOpaque

/-- The components of a nested pair, each with a proof that it is computed. -/
partial def components (x proof : Expr) : MetaM (List (Expr × Expr)) := do
  unless x.isAppOfArity ``Prod.mk 4 || x.isAppOfArity ``Sigma.mk 4 do return [(x, proof)]
  return (← components x.appFn!.appArg! (← mkAppM ``PTree.fst #[proof])) ++
    (← components x.appArg! (← mkAppM ``PTree.snd #[proof]))

/-- Builds a structure from its fields, or reads a field, when the structure has the code of a tuple. -/
def structure? (g : MVarId) (t e f : Expr) : MetaM (Option (List MVarId)) :=
  observing? <| lambdaBoundedTelescope f 1 fun xs body => do
    let finish (h proof : Expr) : MetaM (List MVarId) := do
      unless ← isDefEq (← inferType proof) t do failure
      g.assign proof
      return [h.mvarId!]
    if (← constructorApp? body).isSome then
      let some fields ← fieldsOf? body | failure
      let h ← mkGoal e xs[0]! fields
      return ← finish h h
    let some info ← getProjectionFnInfo? body.getAppFn.constName | failure
    unless body.getAppNumArgs == info.numParams + 1 do failure
    let some fields ← fieldsOf? body.appArg! | failure
    let h ← mkGoal e xs[0]! body.appArg!
    let wanted ← if t.isAppOf ``BTime then mkAppM ``Binary.mk #[body] else pure body
    let some (_, proof) ← (← components fields h).findM? fun c => withReducible (isDefEq c.1 wanted) | failure
    finish h proof

/-- Looking below the constructors at the head of the given terms, an outermost term in `a` on which cases can be
distinguished. -/
partial def splittable? (a : Expr) (ds : List Expr) : MetaM (Option Expr) := do
  if ds.isEmpty then return none
  let mut below : List Expr := []
  for d in ds do
    if let some (c, args) ← constructorApp'? d then below := below ++ (args.extract c.numParams args.size).toList
    else if d.containsFVar a.fvarId! then
      let ty ← whnfR (← inferType d)
      if (← casesRule? ty).isSome then return some d
      if let .const c _ := ty then
        if ← isEnumType c then return some d
  splittable? a below

/-- Splits a match on a list, on a number, on a type with a rule `Foo.ptimeCases`, or on an enumeration. -/
def cases? (g : MVarId) (t f : Expr) : MetaM (Option (List MVarId)) :=
  observing? <| lambdaBoundedTelescope f 1 fun xs body => do
    let some m ← matchMatcherApp? body (alsoCasesOn := true) | failure
    let some d ← splittable? xs[0]! m.discrs.toList | failure
    let t' ← if t.isAppOf ``PTime then pure t else unfoldDefinition t
    let g ← g.replaceTargetDefEq t'
    let some f' ← subject t' | failure
    let ty ← inferType d
    let motive ← withLocalDeclD `s ty fun s => do
      mkLambdaFVars #[xs[0]!, s] ((← kabstract (← Core.betaReduce (f'.beta xs)) d).instantiate1 s)
    check motive
    let rule := (← casesRule? ty).getD ``PTime.finiteCases
    let motive ← Term.TermElabM.run' (Term.exprToSyntax motive)
    let discr ← Term.TermElabM.run' (Term.exprToSyntax (← mkLambdaFVars xs d))
    let (gs, _) ← runTactic g (← `(tactic| apply $(mkIdent rule):ident (f := $motive) (show PTime _ $discr from ?_)))
    let split (g : MVarId) : MetaM (List MVarId) := do
      unless (← instantiateMVars (← g.getType)).isForall do return [g]
      let (x, g) ← g.intro1
      return (← g.cases x).toList.map (·.mvarId)
    return (← gs.mapM split).flatten

/-- Reads a computed table at a computed index. -/
def lookUp? (g : MVarId) (t e dom body : Expr) : MetaM (Option (List MVarId)) := observing? do
  let .app fn arg := body | failure
  let c ← mkConstWithFreshMVarLevels ``PTime.app
  let (ms, bis, concl) ← forallMetaTelescope (← inferType c)
  let n := ms.size
  let fn := Expr.lam `a dom fn .default
  let arg := Expr.lam `a dom arg .default
  unless ← isDefEq (concl.getArg! 1) e <&&> isDefEq (← inferType ms[n - 3]!) (← inferType arg) <&&>
    isDefEq ms[n - 3]! arg <&&> isDefEq (← inferType ms[n - 4]!) (← inferType fn) <&&>
    isDefEq ms[n - 4]! fn <&&> isDefEq concl t do failure
  for (m, bi) in ms.zip bis do
    if bi.isInstImplicit && !(← m.mvarId!.isAssigned) then m.mvarId!.assign (← synthInstance (← inferType m))
  g.assign (mkAppN c ms)
  return [ms[n - 2]!.mvarId!, ms[n - 1]!.mvarId!]

mutual

/-- Solves a goal as far as possible, and returns the goals that are left. -/
partial def solve (s : Search) (seen : List Expr) (g : MVarId) : MetaM (List MVarId) := g.withContext do
  if ← g.isAssigned then return []
  let t ← tidy (← g.getType)
  let g ← g.replaceTargetDefEq t
  if (← observing? (withReducibleAndInstances g.assumption)).isSome then return []
  let some (p, args, pos) ← goal? t | return [g]
  let some f ← subject t | return [g]
  if seen.contains t || seen.length > 400 || !f.isLambda then return [g]
  let next (gs : List MVarId) : MetaM (List MVarId) := return (← gs.mapM (solve s (t :: seen))).flatten
  let k := key p f
  if !f.bindingBody!.hasLooseBVars && (← getEnv).contains (p ++ `const) then
    if let some gs ← tryApply g (← mkConstWithFreshMVarLevels (p ++ `const)) .instances then return ← next gs
  for r in s.rules do
    if r.pred == p && r.hasVars && r.head == k then
      if let some gs ← useFact? g t p f.bindingDomain! args[pos]! (← r.proof) (asIs := true) then return ← next gs
  unless k == ``Finset.univ do
    if let some h ← weaken? g t p args pos then return ← next [h]
  let before ← saveState
  let mut left ← reduce s next g t p args[pos]! f
  let mut best ← saveState
  for r in s.others do
    if left.isEmpty then break
    unless r.pred == p && (r.head == k || r.head == .anonymous) do continue
    before.restore
    let some gs ← tryApply g (← r.proof) .instances | continue
    let left' ← next gs
    if left'.isEmpty || left == [g] || r.head == k && left'.length < left.length then
      left := left'
      best ← saveState
  best.restore
  return left

/-- Reduces a goal by the first step that applies, and passes the new goals to `next`. -/
partial def reduce (s : Search) (next : List MVarId → MetaM (List MVarId)) (g : MVarId) (t : Expr) (p : Name)
    (e f : Expr) : MetaM (List MVarId) := do
  let .lam _ dom body _ := f | return [g]
  let named (c : Name) (tr : TransparencyMode := .instances) : MetaM (Option (List MVarId)) := do
    tryApply g (← mkConstWithFreshMVarLevels c) tr
  let replace (f' : Expr) : MetaM (List MVarId) := do next [← g.replaceTargetDefEq (withSubject t f f')]
  if p == ``PTime && body.isLambda then
    if let some gs ← named ``PTime.lam .default then return ← next gs
  if p == ``PTime then
    if let some gs ← sigma? g t e f then return ← next gs
  let k := key p f
  for r in s.rules do
    if r.pred == p && r.head == k && r.hasVars then
      if let some gs ← useFact? g t p dom e (← r.proof) then return ← next gs
  for r in s.rules do
    if r.pred == p && (r.head == k || r.head == .anonymous) then
      if let some gs ← tryApply g (← r.proof) .instances then return ← next gs
  for r in s.rules do
    if r.pred == p && r.head == k && k != `Complexity.Bits.Idx && k != ``Membership.mem && k != ``DFunLike.coe then
      if let some gs ← tryApply g (← r.proof) .default then return ← next gs
  if let some gs ← splitMatch? g t p f then return ← next gs
  if let some gs ← cases? g t f then return ← next gs
  if let some gs ← structure? g t e f then return ← next gs
  if let some f' ← lambdaBoundedTelescope f 1 fun xs b => do (← unfoldHead? s b).mapM (mkLambdaFVars xs ·) then
    return ← replace f'
  if p == ``PDec then
    for c in if body.isForall then [``PDec.imp, ``PDec.dimp, ``PDec.all] else [] do
      if let some gs ← named c then return ← next gs
    let r ← observing? <| lambdaBoundedTelescope f 1 fun xs b => do
      let args := b.getAppArgs.filter (·.containsFVar xs[0]!.fvarId!)
      if args.isEmpty then failure
      let x ← args.pop.foldrM (fun x y => mkAppM ``Prod.mk #[x, y]) args.back!
      let ty ← inferType x
      if ty.containsFVar xs[0]!.fvarId! || b.getAppFn.containsFVar xs[0]!.fvarId! then failure
      let q ← withLocalDeclD `x ty fun z => do
        let mut y := z
        let mut n := args.size
        let mut q := b.getAppFn
        for x in b.getAppArgs do
          if !x.containsFVar xs[0]!.fvarId! then q := q.app x
          else if n == 1 then q := q.app y
          else
            q := q.app (← mkAppM ``Prod.fst #[y])
            y ← mkAppM ``Prod.snd #[y]
            n := n - 1
        return q.abstract #[z]
      let h ← mkGoal e xs[0]! x
      let proof ← mkAppM ``PDec.of_finite #[.lam `x ty q .default, h]
      unless ← isDefEq (← inferType proof) t do failure
      g.assign proof
      return [h.mvarId!]
    if let some gs := r then return ← next gs
  if p == ``Bounded then
    if let some gs ← named ``Listed.bounded then return ← next gs
  if p == ``PBound then
    for c in [``PBound.add, ``PBound.mul, ``PBound.pow] do
      if let some gs ← named c then return ← next gs
    if body.isAppOfArity ``HPow.hPow 6 && body.appArg!.hasLooseBVars then return [g]
    if let some gs ← named ``PTime.pbound then return ← next gs
  if (← observing? (opaquePred g g.assumption)).isSome then return []
  if p == ``PTime then
    let r ← observing? do
      let some [table, index] ← lookUp? g t e dom body | failure
      guard (← next [table]).isEmpty
      return index
    if let some index := r then return ← next [index]
    if body.getAppFn.isConst || body.getAppFn.isFVar then
      let r ← observing? do
        guard (← lambdaBoundedTelescope f 1 fun _ b => return (← whnf (← inferType b)).isForall)
        let some gs ← named ``PTime.lam .default | failure
        guard (← next gs).isEmpty
      if r.isSome then return []
  return [g]

end

/-- The rule that a proof of `PolyTime f` or `PolyDecidable A` gives for parameters with the code `e`. -/
def callRule? (e proof : Expr) : MetaM (Option Rule) := do
  let ty := (← instantiateMVars (← inferType proof)).cleanupAnnotations
  unless ty.isAppOf ``PolyTime || ty.isAppOf ``PolyDecidable do return none
  let fact ← mkAppM (ty.getAppFn.constName! ++ `onVar) #[proof, e]
  let t ← Meta.transform (← inferType fact) (post := fun b => do
    unless b.isAppOfArity ``Membership.mem 5 && (b.getArg! 3).isApp do return .done b
    let set := b.getArg! 3
    unless set.appArg!.isLambda && (← whnfR (← inferType set)).isAppOf ``Set && set.getAppNumArgs == 2 do return .done b
    return .done (if ← isDefEq set set.appArg! then set.appArg!.beta #[b.appArg!] else b))
  let fact ← mkExpectedTypeHint fact (← tidy t)
  mkRule (pure fact)

/-- `polytime` proves `PolyTime f`, `PolyDecidable A` and the goals of the calculus, by following the shape of `f`.
It uses the hypotheses, and the theorems tagged `ptime` or `polytime`. In `polytime [t₁, …]` each term is a further fact
or rule, or a definition of core Lean or Mathlib that is to be unfolded. Unsolved goals are returned. -/
syntax (name := polytimeTac) "polytime" (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| polytime $[[$ts,*]]?) => focus do
    evalTactic (← `(tactic| try with_reducible first | apply PTime.polyTime | apply PDec.polyDecidable))
    withMainContext do
    let some (_, args, pos) ← goal? (← tidy (← getMainTarget)) | throwError "polytime: not a goal about polynomial time"
    let mut e := args[pos]!
    while e.isAppOf ``ext || e.isAppOf ``sub do e := e.getArg! 1
    let mut rules : Array Rule := #[]
    let mut others : Array Rule := #[]
    let mut unfold : Array Name := #[]
    for t in (ts.map (·.getElems)).getD #[] do
      let proof : MetaM Expr ← match ← (if t.raw.isIdent then observing? (Term.resolveId? t) else pure none) with
        | some (some (.const c _)) => unfold := unfold.push c; pure (mkConstWithFreshMVarLevels c)
        | _ => do let x ← Tactic.elabTerm t none; pure (pure x)
      if let some r ← callRule? e (← proof) then rules := rules.push r
      else if let some r ← mkRule proof then rules := rules.push r
    for d in ← getLCtx do
      if !d.isImplementationDetail && (← isProp d.type) then
        if let some r ← callRule? e d.toExpr then rules := rules.push r
        else if let some r ← mkRule (pure d.toExpr) then
          let ty ← instantiateMVars d.type
          if r.hasVars || ty.isForall then rules := rules.push r
          if !ty.isForall && [`Complexity.PField, `Complexity.PRing].contains r.pred then
            for field in getStructureFields (← getEnv) r.pred do
              let proof ← mkProjection d.toExpr field
              if let some r ← mkRule (pure proof) then rules := rules.push r
    for c in ← labelled `polytime do
      if let some r ← callRule? e (← mkConstWithFreshMVarLevels c) then rules := rules.push r
      else if let some r ← mkRule (mkConstWithFreshMVarLevels c) then others := others.push r
    for c in ← labelled `ptime do
      if let some r ← mkRule (mkConstWithFreshMVarLevels c) then rules := rules.push r
    let s : Search := ⟨rules, others, unfold⟩
    liftMetaTactic fun g => do
      let before ← getMVars (← g.getType)
      let gs ← solve s [] g
      for _ in [0:2] do
        for m in ← getMVars (.mvar g) do
          unless before.contains m do discard <| fillInst m
        for m in gs do discard <| fillInst m
      gs.filterM fun g => return !(← g.isAssigned)

end Complexity.Tactic
