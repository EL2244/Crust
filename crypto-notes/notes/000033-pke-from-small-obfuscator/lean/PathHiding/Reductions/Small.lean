import Shared.Complexity.PolyTime.Calculus.Tactic
import PathHiding.Reductions.SmallRules

/-!
# The tactic `small`

It proves `Small`, `SmallTest` and `AtMost`, and finds the exponent, by following the shape of the term. It uses

* the rules that are tagged `@[small_rule]`;
* facts that end in `HasCirc`, `IsProj`, `Small`, `AtMost` or `≤`, which are tagged in the same way, are in the context, or
  are listed as in `small [h₁, h₂]`. They may contain quantifiers, and may be fields of a structure;
* the fact that a summand of `B` is small.

It unfolds the definitions of this project when nothing else applies.
-/

namespace PathHiding.Tactic
open Lean Meta Elab Tactic
open Complexity.Tactic (tidy)

/-- Instantiates the universal quantifiers of a fact by metavariables, and the existential ones by choice. -/
partial def openFact (h : Expr) (holes : Array MVarId := #[]) : MetaM (Expr × Expr × Array MVarId) := do
  let (ms, _, t) ← forallMetaTelescope (← instantiateMVars (← inferType h)).consumeMData.headBeta
  let (h, holes) := (mkAppN h ms, holes ++ ms.map (·.mvarId!))
  let t := t.consumeMData.headBeta
  match t with
  | .app (.app (.const ``Exists us) α) p => openFact (mkApp3 (.const ``Exists.choose_spec us) α p h) holes
  | _ => return (h, t, holes)

/-- The symbol at the head of a term. -/
def headOf (e : Expr) : Name :=
  match e.getAppFn with
  | .const c _ => c
  | .fvar x => x.name
  | _ => .anonymous

/-- Applies `f` to `x` and simplifies. -/
def applyTo (f x : Expr) : MetaM Expr := do
  let e := (← instantiateMVars f).beta #[x]
  let e ← if e.isAppOf ``Function.uncurry then pure ((← unfoldDefinition? e).getD e) else pure e
  tidy (← zetaReduce e)

/-- A fact, with whether it is about a number, and the head symbol and number of arguments of what it is about. -/
structure Fact where
  instantiate : MetaM (Expr × Expr × Array MVarId)
  number : Bool
  head : Name
  arity : Nat

/-- The facts in a proof. There are several if it proves a conjunction or a structure. -/
partial def factsOf (instantiate : MetaM (Expr × Expr × Array MVarId)) : MetaM (Array Fact) := withNewMCtxDepth do
  let (_, t, _) ← instantiate
  let number (n : Expr) : Array Fact :=
    if n.getAppFn.isMVar then #[] else #[⟨instantiate, true, headOf n, n.getAppNumArgs⟩]
  let map (X f : Expr) : MetaM (Array Fact) := withLocalDeclD `x X fun x => do
    let body ← applyTo f x
    return #[⟨instantiate, false, headOf body, body.getAppNumArgs⟩]
  match t.getAppFnArgs with
  | (``AtMost, #[_, _, n]) | (``LE.le, #[.const ``Nat _, _, n, _]) => return number n
  | (``Small, #[X, _, _, _, _, _, f]) | (``SmallTest, #[X, _, _, _, f])
  | (``Complexity.HasCirc, #[X, _, _, _, f, _]) | (``Complexity.IsProj, #[X, _, _, _, f]) => map X f
  | (c, _) =>
    unless (c == ``And || c.getRoot == `PathHiding) && isStructure (← getEnv) c do return #[]
    (getStructureFields (← getEnv) c).flatMapM fun field => factsOf do
      let (h, _, holes) ← instantiate
      openFact (← mkProjection h field) holes

/-- An unknown element of a type, with pairs split into their components. -/
partial def unknown (t : Expr) : MetaM Expr := do
  match ← whnfR t with
  | .app (.app (.const ``Prod us) l) r => return mkApp4 (.const ``Prod.mk us) l r (← unknown l) (← unknown r)
  | _ => mkFreshExprMVar t

/-- Unfolds the head of `e`, if it is a definition of this project or one of a few combinators. -/
def unfold? (e : Expr) : MetaM (Option Expr) := do
  let c := privateToUserName (headOf e)
  unless c.getRoot == `PathHiding || [``Function.uncurry, ``Function.comp, ``id, ``Ne].contains c do return none
  let some e' ← withDefault (unfoldDefinition? e) | return none
  let e' ← tidy (← withDefault (whnfCore e'))
  return if e' == e then none else some e'

/-- A proof that `n ≤ B`, if `n` is one of the summands of `B`. -/
partial def summand? (n B : Expr) : MetaM (Option Expr) := do
  if ← withReducibleAndInstances (isDefEq n B) then return ← mkAppM ``Nat.le_refl #[B]
  if let (``HAdd.hAdd, #[_, _, _, _, l, r]) := B.getAppFnArgs then
    if let some h ← summand? n r then return ← mkAppM ``Nat.le_trans #[h, ← mkAppM ``Nat.le_add_left #[r, l]]
    (← summand? n l).mapM fun h => do mkAppM ``Nat.le_trans #[h, ← mkAppM ``Nat.le_add_right #[l, r]]
  else (← unfold? B).bindM (summand? n)

/-- The goals that remain after applying `h`. -/
def applyRule (g : MVarId) (h : Expr) : MetaM (List MVarId) :=
  withDefault (g.apply h { newGoals := .nonDependentOnly, synthAssignedInstances := false })

/-- Synthesizes the instances among `holes`, and returns the open propositions. -/
def sideGoals (holes : Array MVarId) : MetaM (List MVarId) :=
  holes.toList.filterM fun m => do
    if ← m.isAssigned then return false
    let t ← instantiateMVars (← m.getType)
    if (← isClass? t).isNone then return ← isProp t
    m.assign (← synthInstance t)
    return false

/-- Uses a fact for a goal about the number `n`. -/
def useForNumber (g : MVarId) (B n : Expr) (fact : Fact) : MetaM (List MVarId) := do
  let (h, t, holes) ← fact.instantiate
  guard (← withReducibleAndInstances (isDefEq (t.getArg! 2) n))
  if t.isAppOf ``AtMost && (← withReducible (isDefEq (t.getArg! 0) B)) then
    guard (← approxDefEq (isDefEq t (← g.getType)))
    g.assign h
    return ← sideGoals holes
  let side ← sideGoals holes
  let step :: rest ← applyRule g (.const (if t.isAppOf ``AtMost then ``AtMost.rebase else ``AtMost.of_le) []) | failure
  guard (← approxDefEq (isDefEq (← step.getType) t))
  step.assign h
  return side ++ rest

/-- Uses a fact for a goal about the map `f`, which has the domain `X`. -/
def useForMap (g : MVarId) (X f : Expr) (fact : Fact) : MetaM (List MVarId) := do
  let (h, t, holes) ← fact.instantiate
  if [``Small, ``SmallTest].any t.isAppOf && (t.getArg! 0).isMVar && (t.getArg! (t.getAppNumArgs - 3)).isMVar then
    guard (← withReducibleAndInstances (approxDefEq (isDefEq t (← g.getType))))
    g.assign h
    return ← sideGoals holes
  let F := t.getArg! (if t.isAppOf ``Small then 6 else 4)
  let inner ← withLocalDeclD `x X fun x => do
    let y ← unknown (t.getArg! 0)
    guard (← withReducibleAndInstances (isDefEq (← withDefault (applyTo F y)) (f.beta #[x])))
    mkLambdaFVars #[x] (← instantiateMVars y)
  let side ← sideGoals holes
  let args := t.getAppArgs.map some
  let h ← if t.isAppOf ``Small then pure (mkApp (mkAppN (.const ``Small.hasCirc []) t.getAppArgs) h)
    else if t.isAppOf ``Complexity.IsProj then pure (mkApp (mkAppN (.const ``hasCirc_zero []) (args.filterMap id)) h)
    else pure h
  let (``Complexity.HasCirc, #[Y, Z, iY, iZ, F, s]) := (← instantiateMVars (← inferType h)).headBeta.getAppFnArgs | failure
  let iX := (← g.getType).getArg! 2
  return side ++ (← applyRule g (mkAppN (.const ``Small.comp []) #[s, X, Y, Z, iX, iY, iZ, F, h, inner]))

/-- Proves a goal, or reports the part of it to which no rule applies. -/
partial def prove (facts : Array Fact) (g : MVarId) : MetaM Unit := withIncRecDepth <| g.withContext do
  if ← g.isAssigned then return
  let t := (← instantiateMVars (← g.getType)).consumeMData.headBeta
  if t.isForall then return ← prove facts (← g.intro1).2
  unless ← isProp t do return
  let next (gs : List MVarId) := gs.forM (prove facts)
  let stuck {α : Type} : MetaM α := throwError "small: no rule for{indentExpr t}"
  if let (``AtMost, #[B, k, n]) := t.getAppFnArgs then
    let n ← tidy n
    let change (n : Expr) := g.replaceTargetDefEq (mkApp3 t.getAppFn B k n)
    if n.nat?.isSome then return ← next (← applyRule g (mkApp2 (.const ``AtMost.const []) B n))
    if let some h ← summand? n B then return ← next (← applyRule g (mkApp3 (.const ``AtMost.of_le_base []) B n h))
    let mut failed : Option Exception := none
    for fact in facts do
      if fact.number && fact.head == headOf n then
        let before ← saveState
        if let some gs ← observing? (do useForNumber (← change n) B n fact) then
          try return ← next gs
          catch error =>
            failed := failed <|> some error
            before.restore
    if let some error := failed then throw error
    let some n ← unfold? n | stuck
    return ← prove facts (← change n)
  unless [``Small, ``SmallTest].any t.isAppOf do return ← g.assumption <|> stuck
  let X := t.getArg! 0
  let under {α : Type} (f : Expr) (k : Expr → Expr → MetaM α) : MetaM α := withLocalDeclD `x X fun x => k x (f.beta #[x])
  let f ← withLocalDeclD `x X fun x => do mkLambdaFVars #[x] (← applyTo t.appArg! x)
  let g ← g.replaceTargetDefEq (.app t.appFn! f)
  let body := f.bindingBody!
  let named (c : Name) : MetaM Unit := do next (← applyRule g (.const c []))
  if !body.hasLooseBVars then return ← named (headOf t ++ `const)
  if body == .bvar 0 then return ← named ``Small.id
  if body.isLambda then return ← named ``Small.pi
  let mine := facts.filter fun fact => !fact.number && fact.head == headOf body
  for fact in mine do
    if fact.arity == body.getAppNumArgs then
      if let some gs ← observing? (useForMap g X f fact) then return ← next gs
  let readTable : MetaM Unit := do
    let .app table index := body | stuck
    let lam (e : Expr) := Expr.lam `x X e .default
    let h ← (if index.hasLooseBVars then mkAppM ``Small.lookup #[lam table, lam index]
      else mkAppM ``Small.entry #[lam table, index]) <|> stuck
    next (← applyRule g h)
  let unfolded ← under f fun x e => do (← unfold? e).mapM (mkLambdaFVars #[x])
  let otherwise : MetaM Unit := do
    let some f := unfolded | readTable
    prove facts (← g.replaceTargetDefEq (.app t.appFn! f))
  if mine.any (·.arity < body.getAppNumArgs) && unfolded.isSome then readTable <|> otherwise
  else if mine.any (·.arity > body.getAppNumArgs) then named ``Small.pi <|> otherwise
  else otherwise

/-- Proves that a number, a map or a test is small, and finds the exponent. -/
syntax (name := smallTactic) &"small" (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| small $[[$terms,*]]?) => withMainContext do
    let mut facts : Array Fact := #[]
    let global (c : Name) := factsOf do openFact (← mkConstWithFreshMVarLevels c)
    for term in (terms.map (·.getElems)).getD #[] do
      facts := facts ++ (← match ← (if term.raw.isIdent then Term.resolveId? term else pure none) with
        | some (.const c _) => global c
        | _ => do factsOf (openFact (← Tactic.elabTerm term none)))
    let mut g ← getMainGoal
    repeat
      let t := (← instantiateMVars (← g.getType)).consumeMData.headBeta
      if t.isForall then g := (← g.intro1).2
      else if t.isAppOf ``Exists then g := (← applyRule g (← mkConstWithFreshMVarLevels ``Exists.intro)).head!
      else break
    let given := facts
    g.withContext do
      let mut facts := given
      for d in ← getLCtx do
        if !d.isImplementationDetail && (← isProp d.type) then facts := facts ++ (← factsOf (openFact d.toExpr))
      let (numbers, maps) := (← (← labelled `small_rule).flatMapM fun c => global c).partition (·.number)
      -- Later facts about numbers are more particular, so they go first.
      prove (facts ++ numbers.reverse ++ maps) g

end PathHiding.Tactic
