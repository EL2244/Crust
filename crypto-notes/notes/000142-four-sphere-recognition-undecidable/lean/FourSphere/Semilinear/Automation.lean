import FourSphere.Semilinear.Logic

/-!
# How the tactic `semilinear` works

It follows the shape of a formula or a term. At each step it tries the known facts, then the rules, and then unfolds a
definition. Its users import `Semilinear.Tactic`, which has all the rules.
-/
namespace FourSphere.Automation

open Lean Meta Elab Tactic Complexity

theorem computable_id {α : Type} [Coded α] : TuringComputable fun a : α => a := by computable

theorem computable_fst {α β γ : Type} [Coded α] [Coded β] [Coded γ] {f : α → β × γ} (h : TuringComputable fun a => f a) :
    TuringComputable fun a => (f a).1 := TuringComputable.comp (f := fun p : β × γ => p.1) (by computable) h

theorem computable_snd {α β γ : Type} [Coded α] [Coded β] [Coded γ] {f : α → β × γ} (h : TuringComputable fun a => f a) :
    TuringComputable fun a => (f a).2 := TuringComputable.comp (f := fun p : β × γ => p.2) (by computable) h

/-- What a fact is about. -/
inductive Subject | set | map | point

/-- For each of the six public notions: whether it is about a family, and what the members are. -/
def notions : List (Name × Bool × Subject) :=
  [(``IsSemilinear, false, .set), (``IsSemilinearMap, false, .map), (``IsRational, false, .point),
    (``Effective, true, .set), (``EffectiveMap, true, .map), (``EffectivePoint, true, .point)]

/-- Beta reduction, and reduction of the components of an explicit pair. -/
def tidy (e : Expr) : MetaM Expr := do
  Core.transform (← instantiateMVars e) (post := fun e => do
    if e.isHeadBetaTarget then return .visit e.headBeta
    if let .mdata _ e := e then return .done e
    let args := e.getAppArgs
    for (c, i) in [(``Prod.fst, 2), (``Prod.snd, 3)] do
      if e.isAppOf c && args.size ≥ 3 && args[2]!.isAppOfArity ``Prod.mk 4 then
        return .done (mkAppN (args[2]!.getArg! i) (args.extract 3 args.size)).headBeta
    return .done e)

/-- The symbol by which rules are looked up. For a membership it is that of the set. -/
def key (e : Expr) : HeadIndex := if e.isAppOfArity ``Membership.mem 5 then (e.getArg! 3).toHeadIndex else e.toHeadIndex

/-- Makes the unknown `m` a pair of unknowns, as long as `e` mentions its components. -/
partial def splitUnknown (e m : Expr) : MetaM Unit := do
  let isComponent (t : Expr) := (t.isAppOfArity ``Prod.fst 3 || t.isAppOfArity ``Prod.snd 3) && t.appArg! == m
  let some t := (← tidy e).find? isComponent | return
  let l ← mkFreshExprMVar (t.getArg! 0)
  let r ← mkFreshExprMVar (t.getArg! 1)
  m.mvarId!.assign (mkApp4 (.const ``Prod.mk t.getAppFn.constLevels!) (t.getArg! 0) (t.getArg! 1) l r)
  splitUnknown e l
  splitUnknown e r

/-- Applies a function to an unknown argument, and returns the argument and the value. -/
def atUnknown (f : Expr) : MetaM (Expr × Expr) := do
  let m ← mkFreshExprMVar (← whnfD (← inferType f)).bindingDomain!
  splitUnknown (.app f m) m
  return (m, ← tidy (.app f m))

/-- The unknown argument of a set or a map, and the expression that a fact about it covers. -/
def pattern : Subject → Expr → MetaM (Option Expr × Expr)
  | .point, c => return (none, c)
  | .map, f => do let (m, e) ← atUnknown f; return (m, e)
  | .set, s => do
    let p ← if s.isAppOfArity ``Set.ofPred 2 then pure s.appArg! else
      let E := (← whnfD (← inferType s)).bindingDomain!
      pure (mkApp4 (.const ``Membership.mem [0, 0]) E (.app (.const ``Set [0]) E)
        (.app (.const ``Set.instMembership [0]) E) s)
    let (m, e) ← atUnknown p
    return (m, e)

/-- A fact, a rule about `Definable` or `DefinableMap`, or an equation or equivalence to rewrite with. -/
structure Rule where
  key : HeadIndex
  conclusion : Name
  proof : MetaM Expr

def mkRule (proof : MetaM Expr) : MetaM (Option Rule) := withoutModifyingMCtx do
  let (_, _, t) ← forallMetaTelescope (← tidy (← inferType (← proof)))
  let .const c _ := t.getAppFn | return none
  if let some (family, subject) := notions.lookup c then
    let s ← if family then (·.2) <$> atUnknown t.appArg! else pure t.appArg!
    return some ⟨key (← pattern subject s).2, c, proof⟩
  if c == ``Definable || c == ``DefinableMap then
    return some ⟨← lambdaBoundedTelescope t.appArg! 2 fun _ b => pure (key b), c, proof⟩
  if c == ``Iff || c == ``Eq then return some ⟨key t.appFn!.appArg!, c, proof⟩
  return none

/-- The facts inside a hypothesis: under quantifiers, in conjunctions, and in this project's structures and
definitions. -/
def factsIn (h : Expr) : Nat → MetaM (Array Expr)
  | 0 => return #[]
  | depth + 1 => do
    forallTelescope (← tidy (← inferType h)) fun xs t => do
      let .const c _ := t.getAppFn | return #[]
      if (notions.lookup c).isSome then return #[h]
      let h := mkAppN h xs
      let env ← getEnv
      let parts ←
        if c == ``Exists then pure #[← mkAppM ``Exists.choose_spec #[h]]
        else if c != ``And && c.getRoot != `FourSphere then pure #[]
        else if isStructure env c then (getStructureFields env c).mapM (mkProjection h)
        else (← unfoldDefinition? t).toArray.mapM (mkExpectedTypeHint h)
      parts.flatMapM fun part => do (← factsIn part depth).mapM (mkLambdaFVars xs ·)

/-- One step of unfolding. The operations of a class are left alone, except for coercions to functions. -/
partial def unfoldStep (e : Expr) : MetaM (Option Expr) := do
  if e.isAppOfArity ``Membership.mem 5 then
    unless (← whnfR (e.getArg! 1)).isAppOf ``Set do return none
    return (← unfoldStep (e.getArg! 3)).map fun s => mkApp2 e.appFn!.appFn! s e.appArg!
  match e.getAppFn with
  | .fvar x => return (← x.getValue?).map (·.beta e.getAppArgs)
  | .letE _ _ v b _ => return (b.instantiate1 v).beta e.getAppArgs
  | .proj ``Prod i p => return mkAppN (← mkAppM (if i == 0 then ``Prod.fst else ``Prod.snd) #[p]) e.getAppArgs
  | f =>
    let e' ← whnfCore e
    if e' != e then return e'
    if f.isConstOf ``DFunLike.coe || f.isConstOf ``EquivLike.coe then unfoldProjInst? e else unfoldDefinition? e

/-- A proof that a structure of propositions is the conjunction of its fields. -/
def asConjunction (e : Expr) : MetaM (Option Expr) := do
  let .const c levels := e.getAppFn | return none
  unless isStructure (← getEnv) c do return none
  let make := mkAppN (.const (getStructureCtor (← getEnv) c).name levels) e.getAppArgs
  withLocalDeclD `h e fun h => do
    let fields ← (getStructureFields (← getEnv) c).mapM (mkProjection h)
    let all ← fields.foldrM (fun p q => mkAppM ``And.intro #[p, q]) (.const ``True.intro [])
    withLocalDeclD `k (← inferType all) fun k => do
      let parts := (Array.range fields.size).map fun i => Expr.proj ``And 0 (Nat.repeat (.proj ``And 1) i k)
      mkAppM ``Iff.intro #[← mkLambdaFVars #[h] all, ← mkLambdaFVars #[k] (mkAppN make parts)]

def tryApply (g : MVarId) (e : Expr) (mode := TransparencyMode.instances) : MetaM (Option (List MVarId)) :=
  observing? <| withTransparency mode <| g.apply e { synthAssignedInstances := false }

def applyRule (g : MVarId) (c : Name) (mode := TransparencyMode.instances) : MetaM (Option (List MVarId)) := do
  tryApply g (← mkConstWithFreshMVarLevels c) mode

/-- The premises that are left when a theorem has been matched. -/
def premises (ms : Array Expr) (kinds : Array BinderInfo) : MetaM (List MVarId) := do
  for m in ms, kind in kinds do
    if kind.isInstImplicit && !(← m.mvarId!.isAssigned) then m.mvarId!.inferInstance
  (ms.toList.map (·.mvarId!)).filterM fun m => do return !(← m.isAssigned) && (← isProp (← m.getType))

/-- Opens the subject `fun a x => body` of a goal. -/
def withBody {γ : Type} (f : Expr) (k : Expr → Expr → Expr → MetaM γ) : MetaM γ := do
  forallBoundedTelescope (← inferType f) (some 2) fun xs _ => do k xs[0]! xs[1]! (← tidy (mkAppN f xs))

/-- Uses a fact about a set, a map or a point for the goal `g`, whose subject is `f`. -/
def useFact (g : MVarId) (f : Expr) (r : Rule) : MetaM (Option (List MVarId)) := observing? do
  let some (family, subject) := notions.lookup r.conclusion | failure
  let proof ← r.proof
  let (ms, kinds, t) ← forallMetaTelescope (← tidy (← inferType proof))
  let arguments ← withBody f fun a x body => do
    let (π, s) ← if family then (fun p => (some p.1, p.2)) <$> atUnknown t.appArg! else pure (none, t.appArg!)
    let (u, p) ← pattern subject s
    guard (← withReducibleAndInstances (isDefEq p body))
    let π ← π.toArray.mapM fun π => do mkLambdaFVars #[a] (← instantiateMVars π)
    guard (!π.any (·.containsFVar x.fvarId!))
    return π ++ (← u.toArray.mapM fun u => do mkLambdaFVars #[a, x] (← instantiateMVars u))
  let left ← premises ms kinds
  let use := Expr.const (r.conclusion ++ `use) []
  let (us, kinds, conclusion) ← forallMetaTelescope (← inferType use)
  let explicit := (us.zip kinds).filterMap fun (u, kind) => if kind.isExplicit then some u else none
  for u in explicit, v in #[mkAppN proof ms] ++ arguments do
    guard (← isDefEq (← inferType u) (← inferType v))
    u.mvarId!.assign v
  guard (← isDefEq conclusion (← g.getType))
  g.assign (mkAppN use us)
  return left ++ (← premises us kinds)

/-- Rewrites the body of the goal with the equation or equivalence that `prove` finds for it. -/
def rewriteBody (g : MVarId) (prove : Expr → MetaM (Option Expr)) : MetaM (Option (List MVarId)) := observing? do
  let t ← g.getType
  let (f, proof) ← withBody t.appArg! fun a x body => do
    let some proof ← prove body | failure
    let isEquation := t.isAppOf ``Definable && (← tidy (← inferType proof)).isAppOf ``Eq
    let proof ← instantiateMVars (← if isEquation then mkAppM ``Iff.of_eq #[proof] else pure proof)
    return (← mkLambdaFVars #[a, x] (← tidy (← inferType proof)).appArg!, ← mkLambdaFVars #[a, x] proof)
  let rest ← mkFreshExprSyntheticOpaqueMVar (.app t.appFn! f)
  g.assign (mkApp4 (mkAppN (.const (t.getAppFn.constName! ++ `congr) []) t.appFn!.getAppArgs) f t.appArg! rest proof)
  return [rest.mvarId!]

def useRule (g : MVarId) (r : Rule) : MetaM (Option (List MVarId)) := do
  let proof ← r.proof
  unless r.conclusion == ``Iff || r.conclusion == ``Eq do return ← tryApply g proof
  rewriteBody g fun body => do
    let (ms, kinds, t) ← forallMetaTelescope (← tidy (← inferType proof))
    guard (← withReducibleAndInstances (isDefEq t.appFn!.appArg! body))
    guard (← premises ms kinds).isEmpty
    return mkAppN proof ms

/-- The step for the goal when no fact settles it. -/
def step (rules : Array Rule) (g : MVarId) : MetaM (Option (List MVarId)) := do
  let t ← g.getType
  let f := t.appArg!
  let body := f.bindingBody!.bindingBody!
  if t.isAppOf ``Definable then
    unless body.hasLooseBVars do return ← applyRule g ``Definable.const
  else if body == .bvar 0 then return ← applyRule g ``DefinableMap.id .default
  else if body.isLambda then return ← applyRule g ``DefinableMap.pi .default
  for r in rules do
    if let some gs ← useRule g r then return gs
  let isEntry ← withBody f fun _ _ b => do
    let .app _ i := b | return false
    return (← whnfR (← inferType i)).isAppOf ``Fin
  if t.isAppOf ``DefinableMap && isEntry && !body.appArg!.hasLooseBVars then
    let vector ← withBody f fun a x b => mkLambdaFVars #[a, x] b.appFn!
    if let some e ← observing? (mkAppOptM ``DefinableMap.apply #[t.getArg! 0, t.getArg! 1, t.getArg! 3, t.getArg! 4,
        (← whnfR (← inferType body.appArg!)).appArg!, vector, body.appArg!]) then
      return ← tryApply g e .default
  if let some f ← withBody f fun a x b => do (← unfoldStep b).mapM (mkLambdaFVars #[a, x] ·) then
    return [← g.replaceTargetDefEq (.app t.appFn! f)]
  if t.isAppOf ``Definable then rewriteBody g asConjunction else return none

def byComputable (g : MVarId) : TermElabM Unit := do
  for left in ← Tactic.run g (withoutRecover do evalTactic (← `(tactic| computable))) do
    left.withContext do throwError "semilinear: `computable` leaves{indentExpr (← left.getType)}"

/-- The state holds the proofs found so far, because unfolding a definition repeats its arguments. -/
abbrev SolveM := StateRefT (Std.HashMap Expr Expr) TermElabM

/-- Proves the goal with `prove`, unless it has been proved before. -/
def remembering (g : MVarId) (prove : SolveM Unit) : SolveM Unit := do
  let t ← g.getType
  if let some proof := (← get)[t]? then
    if (collectFVars {} proof).fvarIds.all (← getLCtx).contains then return ← g.assign proof
  prove
  if t.isAppOf ``DefinableMap then
    let proof ← instantiateMVars (.mvar g)
    unless proof.hasMVar do modify (·.insert t proof)

/-- Proves a goal of any of the forms that the tactic knows, or a side condition that is a hypothesis. -/
partial def solve (rules : Array Rule) (g : MVarId) : SolveM Unit := withIncRecDepth do
  if ← g.isAssigned then return
  g.withContext do
  let all (gs : List MVarId) := gs.forM (solve rules)
  let t ← tidy (← g.getType)
  let g ← g.replaceTargetDefEq t
  let c := t.getAppFn.constName?.getD .anonymous
  if ← withReducible g.assumptionCore then return
  if t.isForall then return ← solve rules (← g.intro1).2
  if c == ``TuringComputable then
    for c in [``computable_id, ``computable_fst, ``computable_snd] do
      if let some gs ← applyRule g c then return ← all gs
    return ← byComputable g
  if c == ``IsDecidable then
    if let some gs ← applyRule g ``Definable.isDecidable then return ← all gs
  if (notions.lookup c).isSome then
    if let some gs ← applyRule g (c ++ `of_definable) then return ← all gs
  unless c == ``Definable || c == ``DefinableMap do throwError "semilinear: cannot prove{indentExpr t}"
  let (f, k) ← withBody t.appArg! fun a x b => return (← mkLambdaFVars #[a, x] b, key b)
  let g ← g.replaceTargetDefEq (.app t.appFn! f)
  g.setType (.app t.appFn! f)
  let (facts, others) := (rules.filter (·.key == k)).partition fun r => (notions.lookup r.conclusion).isSome
  remembering g do
  let start ← Term.saveState
  let mut error : Option Exception := none
  for attempt in (facts.map (useFact g f)).push (step others g) do
    if let some gs ← attempt then
      try return ← all gs
      catch e => error := error <|> some e; start.restore
  if let some [h] ← applyRule g ``Definable.of_decidable then
    try return ← byComputable h catch _ => start.restore
  if let some e := error then throw e
  withBody (γ := Unit) f fun _ _ b => throwError "semilinear: no rule or fact for{indentExpr b}"

/-- Proves `IsSemilinear`, `IsSemilinearMap`, `IsRational`, `Effective`, `EffectiveMap` or `EffectivePoint` of anything
that is defined by a first-order formula in linear arithmetic, and `IsDecidable` of such a sentence. It uses the
hypotheses, the theorems that are tagged `@[semilinear]`, and the facts and equations in `semilinear [h₁, …]`. -/
syntax (name := semilinearTactic) "semilinear" (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| semilinear $[[$terms,*]]?) => withMainContext do
    let mut proofs : Array (MetaM Expr) := #[]
    for t in (terms.map (·.getElems)).getD #[] do
      let h ← match ← (if t.raw.isIdent then observing? (Term.resolveId? t) else pure none) with
        | some (some h) => pure h
        | _ => Tactic.elabTerm t none
      if let .const c _ := h then proofs := proofs.push (mkConstWithFreshMVarLevels c)
      else
        let facts ← factsIn h 7
        proofs := proofs ++ (if facts.isEmpty then #[h] else facts).map pure
    for d in ← getLCtx do
      unless d.isImplementationDetail || d.binderInfo.isInstImplicit do
        proofs := proofs ++ (← factsIn d.toExpr 7).map pure
    proofs := proofs ++ (← labelled `semilinear).map fun c => mkConstWithFreshMVarLevels c
    (solve (← proofs.filterMapM fun p => mkRule p) (← getMainGoal)).run' {}
    replaceMainGoal []

end FourSphere.Automation
