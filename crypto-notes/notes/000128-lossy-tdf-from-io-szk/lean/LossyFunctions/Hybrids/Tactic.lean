import LossyFunctions.Hybrids.Numbers

/-!
# The tactic `small`

It proves `Small`, `SmallNat`, `Short`, `Poly`, `Exp` and `s ≤ t` by following the shape of the expression. It uses the
hypotheses, the facts given in brackets and the rules tagged `small_rule`, and it unfolds this project's definitions.
What it cannot prove is left as a goal.
-/

namespace LossyFunctions.Tactic
open Lean Meta Elab Tactic

/-- The number of variables that the family of each predicate binds. -/
def binders (pred : Name) : Option Nat :=
  if pred == ``Small || pred == ``SmallNat then some 2
  else if pred == ``Short || pred == ``Poly || pred == ``Exp then some 1 else none

/-- Runs `k` on the bound variables of a family and on its body. -/
def withBody {α : Type} (family : Expr) (n : Nat) (k : Array Expr → Expr → MetaM α) : MetaM α := do
  forallBoundedTelescope (← inferType family) n fun xs _ => do k xs (← whnfCore (mkAppN family xs).headBeta)

/-- The outermost symbol. -/
def symbol (e : Expr) : Name :=
  match e.getAppFn with
  | .const c _ => c
  | .fvar x => x.name
  | .lam .. => `lambda
  | .forallE .. => `pi
  | .proj ``Prod 0 _ => ``Prod.fst
  | .proj ``Prod 1 _ => ``Prod.snd
  | _ => .anonymous

/-- The family of which a claim speaks. -/
def family (claim : Expr) : Expr := if symbol claim == ``Short then claim.appFn!.appArg! else claim.appArg!

/-- The predicate of a claim and the outermost symbol of its family. -/
def shape (claim : Expr) : MetaM (Option (Name × Name)) := do
  let claim ← whnfR (← instantiateMVars claim)
  let some n := binders (symbol claim) | return none
  withBody (family claim) n fun _ body => do
    return some (symbol claim, symbol (← if symbol claim == ``Short then whnfR body else pure body))

structure Knowledge where
  facts : Array (Name × Name × Expr) := #[]
  /-- Inequalities between scales, each with its two sides. -/
  order : Array (Expr × Expr × Expr) := #[]
  rules : Array (Name × Name × Name) := #[]

def fillInstances (args : Array Expr) (infos : Array BinderInfo) : MetaM Unit := do
  for a in args, info in infos do
    if info.isInstImplicit && !(← a.mvarId!.isAssigned) then a.mvarId!.assign (← synthInstance (← inferType a))

/-- Applies a lemma whose last argument is `h`. -/
def forward (name : Name) (h : Expr) : MetaM (Option Expr) := observing? do
  let c ← mkConstWithFreshMVarLevels name
  let (args, infos, _) ← forallMetaTelescope (← inferType c)
  guard (← withReducibleAndInstances (isDefEq (← inferType args.back!) (← inferType h)))
  args.back!.mvarId!.assign h
  fillInstances args infos
  instantiateMVars (mkAppN c args)

/-- Records a fact, with the bounds on lengths that it contains. -/
partial def learn (k : Knowledge) (h : Expr) : MetaM Knowledge := do
  let claim ← whnfR (← instantiateMVars (← inferType h))
  let derive (k : Knowledge) (names : List Name) : MetaM Knowledge :=
    names.foldlM (init := k) fun k name => do
      match ← forward name h with
      | some h => learn k h
      | none => pure k
  if claim.isAppOf ``MuchLess then return ← derive k [``MuchLess.le]
  if claim.isAppOfArity ``LE.le 4 && (claim.getArg! 0).isAppOf ``Scale then
    return { k with order := k.order.push (claim.getArg! 2, claim.getArg! 3, h) }
  let some (pred, head) ← shape claim | return k
  for (p, s, old) in k.facts do
    if p == pred && s == head then
      if (← Core.betaReduce (← inferType old)) == (← Core.betaReduce claim) then return k
  derive { k with facts := k.facts.push (pred, head, h) } <|
    if pred == ``Small then [``Small.dom, ``Small.cod]
    else if pred == ``SmallNat then [``SmallNat.dom]
    else if pred != ``Short then []
    else if head == ``Prod then [``Short.left, ``Short.right]
    else if head == ``Option then [``Short.of_option]
    else if head == `pi then [``Short.length] else []

/-- A chain of known inequalities from one scale to another. -/
def chain (k : Knowledge) (s t : Expr) : Nat → MetaM (Option Expr)
  | 0 => pure none
  | depth + 1 => do
    if ← withReducibleAndInstances (isDefEq s t) then return some (← mkAppM ``le_refl #[s])
    if t.isAppOf ``Top.top then return some (← mkAppOptM ``le_top #[none, none, none, some s])
    for (a, b, h) in k.order do
      if ← withReducibleAndInstances (isDefEq a s) then
        if let some rest ← chain k b t depth then return some (← mkAppM ``le_trans #[h, rest])
    return none

def rule (goal : MVarId) (name : Name) : MetaM (List MVarId) := withReducibleAndInstances do
  goal.apply (← mkConstWithFreshMVarLevels name) { synthAssignedInstances := false }

/-- An unknown element of a type, as a tuple of unknowns if `split` is set. -/
partial def unknown (type : Expr) (split : Bool) : MetaM Expr := do
  let type ← whnfR type
  if split && type.isAppOfArity ``Prod 2 then
    let (a, b) := (type.getArg! 0, type.getArg! 1)
    return mkApp4 (mkConst ``Prod.mk type.getAppFn.constLevels!) a b (← unknown a split) (← unknown b split)
  else mkFreshExprMVar type

/-- Evaluates the projections of explicit pairs. -/
def project (e : Expr) : CoreM Expr := Core.transform e (post := fun e =>
  let component (pair : Expr) (j : Nat) := if pair.isAppOfArity ``Prod.mk 4 then pair.getArg! (2 + j) else e
  return .done <| match e with
    | .proj ``Prod j pair => component pair j
    | _ => if e.isAppOfArity ``Prod.fst 3 then component e.appArg! 0
      else if e.isAppOfArity ``Prod.snd 3 then component e.appArg! 1 else e)

/-- Uses a fact: as it stands, or as a subroutine whose argument remains to be computed. -/
def fact (goal : MVarId) (claim : Expr) (h : Expr) (split : Bool) : MetaM (List MVarId) := do
  let known ← whnfR (← instantiateMVars (← inferType h))
  let isCall := binders (symbol claim) == some 2
  let c ← mkConstWithFreshMVarLevels (symbol claim ++ if isCall then `call else `mono)
  let (args, infos, conclusion) ← forallMetaTelescope (← inferType c)
  let last (n : Nat) := args[args.size - n]!
  guard (← isDefEq (last (if isCall then 4 else 2)) h)
  if isCall then
    let argument ← withBody claim.appArg! 2 fun xs body => do
      let f := (mkApp known.appArg! xs[0]!).headBeta
      let y ← unknown (← whnf (← inferType f)).bindingDomain! split
      guard (← withReducibleAndInstances (isDefEq (← project (← Core.betaReduce (mkApp f y))) body))
      let y ← instantiateMVars y
      guard (!y.hasExprMVar && y != body)
      mkLambdaFVars xs y
    guard (← isDefEq (last 3) argument)
  guard (← withReducibleAndInstances (isDefEq conclusion claim))
  fillInstances args infos
  goal.assign (mkAppN c args)
  return if isCall then [(last 2).mvarId!, (last 1).mvarId!] else [(last 1).mvarId!]

def unfoldable (c : Name) : Bool :=
  (`LossyFunctions).isPrefixOf (privateToUserName c) && c != ``Scale.size && c != ``fit ||
    [``Function.comp, ``id, ``Function.uncurry, ``Prod.map, ``Ne, ``GT.gt, ``GE.ge].contains c

/-- Tries the ways to proceed in turn. If none closes the goal, the first that applies is kept. -/
partial def solve (k : Knowledge) (goal : MVarId) : MetaM (List MVarId) := goal.withContext do
  if ← goal.isAssigned then return []
  let claim ← whnfR (← instantiateMVars (← goal.getType))
  if claim.isAppOfArity ``LE.le 4 then
    let some h ← chain k (claim.getArg! 2) (claim.getArg! 3) 10 | return [goal]
    goal.assign h
    return []
  let some (pred, head) ← shape claim | return [goal]
  let n := (binders pred).getD 0
  let (isConstant, isInput, isEntry) ← withBody (family claim) n fun xs body => do
    let isEntry ← if body.isApp then pure ((← whnfR (← inferType body.appArg!)).isAppOf ``Fin) else pure false
    return (!(← Core.betaReduce body).containsFVar xs.back!.fvarId!, body == xs.back!, isEntry)
  let mut ways : Array (MetaM (List MVarId)) := #[]
  if isConstant then ways := ways.push (rule goal (pred ++ `const))
  if isInput then ways := ways.push (rule goal ``Small.id)
  for (p, s, h) in k.facts do
    if p == pred && s == head then ways := ways.push (fact goal claim h false <|> fact goal claim h true)
  for (p, s, name) in k.rules do
    if p == pred && s == head then ways := ways.push (rule goal name)
  if pred == ``Exp then ways := ways.push (rule goal ``Exp.of_poly)
  if pred == ``Small && isEntry then ways := ways.push (rule goal ``Small.entry)
  if unfoldable head && pred != ``Short then ways := ways.push do
    let unfolded ← withBody (family claim) n fun xs body => do mkLambdaFVars xs (← unfoldDefinition body)
    return [← goal.replaceTargetDefEq (mkApp claim.appFn! unfolded)]
  let start ← Meta.saveState
  let mut best := none
  for way in ways do
    if let some goals ← observing? way then
      let left ← goals.flatMapM (solve k)
      if left.isEmpty then return []
      if best.isNone then best := some (← Meta.saveState, left)
      start.restore
  let some (state, left) := best | return [goal]
  state.restore
  return left

/-- Proves that a function has a small circuit, or that a number or a length is small. -/
syntax "small" (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| small $[[$terms,*]]?) => withMainContext do
    let mut k : Knowledge := {}
    for t in (terms.map (·.getElems)).getD #[] do k ← learn k (← Tactic.elabTerm t none)
    for d in ← getLCtx do
      if !d.isImplementationDetail && (← isProp d.type) then k ← learn k d.toExpr
    for name in ← labelled `small_rule do
      if let some (pred, head) ← forallTelescope (← getConstInfo name).type fun _ claim => shape claim then
        k := { k with rules := k.rules.push (pred, head, name) }
    liftMetaTactic (solve k)

end LossyFunctions.Tactic
