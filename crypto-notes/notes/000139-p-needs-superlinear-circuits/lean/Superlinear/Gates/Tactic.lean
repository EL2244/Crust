import Shared.Complexity.Definitions.Bits

/-! # A tactic that counts gates (Appendices A to C)

The paper's appendices count the gates of every construction by hand. Here the tactic `gates` does it. It proves a goal
`HasCirc f s` by following the expression for `f`. It knows the lemmas marked `@[gate_rule]`, the hypotheses, and the
facts listed in `gates [h₁, h₂]`. A `let`, or a subterm that does not depend on the index of a loop around it, is
computed only once. If `omega` cannot compare the count with `s`, this comparison is left as a goal.

Nothing in this file has to be trusted, or read: the tactic only puts lemmas together, most of them from `Rules.lean`
and `Numbers.lean`, and the kernel checks the result. This file has the search, `find_circuit`. The tactic `gates`
itself, which adds the comparison of the sizes, is at the top of `Rules.lean`.

Below, a *target* is the expression `HasCirc f` without a size, and the result is a proof of it with some size. -/

/-- A rule for the tactic `gates`. -/
register_label_attr gate_rule

namespace Superlinear.GateCounting
open Lean Meta Elab Tactic Complexity

/-- What is known, the side conditions that have come up, and the first function for which no rule was found. -/
structure Search where
  facts : Array Expr
  rules : Array (Name × Expr)
  sideGoals : IO.Ref (Array MVarId)
  stuckAt : IO.Ref (Option MessageData)

/-- Reduces applications of functions, patterns that take a pair apart, and projections of pairs. -/
def tidy (e : Expr) : MetaM Expr := do
  Meta.transform (← instantiateMVars e) (post := fun e => do
    let e ← match e.consumeMData with
      | .proj ``Prod 0 s => mkAppM ``Prod.fst #[s]
      | .proj ``Prod 1 s => mkAppM ``Prod.snd #[s]
      | e => pure e
    if e.isHeadBetaTarget then return .visit e.headBeta
    if let .reduced body ← reduceMatcher? e then return .visit body
    let args := e.getAppArgs
    if args.size ≥ 3 && args[2]!.isAppOfArity ``Prod.mk 4 then
      if e.isAppOf ``Prod.fst then return .visit (mkAppN (args[2]!.getArg! 2) (args.extract 3 args.size))
      if e.isAppOf ``Prod.snd then return .visit (mkAppN (args[2]!.getArg! 3) (args.extract 3 args.size))
    return .done e)

/-- The count is visibly zero. -/
partial def isZero (e : Expr) : Bool :=
  e.nat? == some 0 ||
  (e.isAppOfArity ``HAdd.hAdd 6 && isZero (e.getArg! 4) && isZero (e.getArg! 5)) ||
  (e.isAppOfArity ``Max.max 4 && isZero (e.getArg! 2) && isZero (e.getArg! 3)) ||
  (e.isAppOfArity ``HMul.hMul 6 && isZero (e.getArg! 5))

/-- The symbol under which a rule for this expression is filed. -/
def symbol (e : Expr) : Name := if e.isForall then `all else e.getAppFn.constName?.getD .anonymous

def unify (a b : Expr) : MetaM Unit := do
  unless ← withTransparency .instances (isDefEq a b) do throwError "gates: mismatch{indentExpr a}{indentExpr b}"

/-- Applies a lemma to its explicit arguments, as a proof of the target. -/
def applyLemma (name : Name) (target : Expr) (args : Array Expr) (targetFirst := false) : MetaM Expr := do
  let (holes, kinds, conclusion) ← forallMetaTelescope (← inferType (mkConst name))
  if targetFirst then unify conclusion.appFn! target
  let mut k := 0
  for hole in holes, kind in kinds do
    if kind.isExplicit then
      unify (← inferType hole) (← inferType args[k]!)
      unify hole args[k]!
      k := k + 1
  unify conclusion.appFn! target
  for hole in holes, kind in kinds do
    if kind.isInstImplicit && !(← hole.mvarId!.isAssigned) then unify hole (← synthInstance (← inferType hole))
  instantiateMVars (mkAppN (mkConst name) holes)

/-- The target for another function of the same input. Its body has the input as its one loose variable. -/
def targetFor (target body : Expr) : MetaM Expr := do
  let f := Expr.lam `x (target.getArg! 0) body .default
  let .forallE _ _ T _ ← whnfR (← inferType f) | failure
  guard !T.hasLooseBVars
  let encoding ← synthInstance (mkApp (mkConst ``Bits) T)
  return mkApp5 (mkConst ``HasCirc) (target.getArg! 0) T (target.getArg! 2) encoding f

/-- A tuple of the given type whose components, down to the given depth, are unknown functions of the input. -/
partial def unknownTuple (input type : Expr) (depth : Nat) : MetaM Expr := do
  let T ← whnfR type
  if depth > 0 && T.isAppOfArity ``Prod 2 then
    return mkApp4 (mkConst ``Prod.mk [0, 0]) (T.getArg! 0) (T.getArg! 1)
      (← unknownTuple input (T.getArg! 0) (depth - 1)) (← unknownTuple input (T.getArg! 1) (depth - 1))
  return mkApp (← mkFreshExprMVar (← mkArrow input type)) (.bvar 0)

def sameHead (a b : Expr) : Bool :=
  match a.getAppFn, b.getAppFn with
  | .const a _, .const b _ => a == b
  | .fvar a, .fvar b => a == b
  | .lam .., .lam .. | .forallE .., .forallE .. => true
  | _, _ => false

/-- The expression is a part of the input `x`. -/
partial def isPartOf (x e : Expr) : Bool :=
  e == x || match e with
    | .app f a =>
      if f.isAppOfArity ``Prod.fst 2 || f.isAppOfArity ``Prod.snd 2 then isPartOf x a
      else !a.containsFVar x.fvarId! && isPartOf x f
    | _ => false

/-- The subterms that depend on the input and can be moved out of a loop. -/
partial def loopInvariants (x e : Expr) (inLoop : Bool) (found : Array Expr) : Array Expr :=
  if !e.containsFVar x.fvarId! || isPartOf x e then found else
  let found := if inLoop && !e.hasLooseBVars && e.isApp && !found.contains e then found.push e else found
  match e with
  | .app f a => loopInvariants x a inLoop (loopInvariants x f inLoop found)
  | .lam _ _ b _ => loopInvariants x b true found
  | .forallE _ d b _ => loopInvariants x b (inLoop || b.hasLooseBVar 0) (loopInvariants x d inLoop found)
  | .letE _ _ v b _ => loopInvariants x b inLoop (loopInvariants x v inLoop found)
  | _ => found

/-- Tries one way of finding a circuit, and undoes its effects if it fails. -/
def attempt (c : Search) (way : MetaM Expr) : MetaM (Option Expr) := do
  let state ← saveState
  let goals ← c.sideGoals.get
  try return some (← way) catch _ => state.restore; c.sideGoals.set goals; return none

def isAboutCircuits (T : Expr) : Bool := T.consumeMData.getForallBody.consumeMData.isAppOfArity ``HasCirc 6

mutual

/-- Fills in the premises of a rule: first the instances, then the circuits, and last the side conditions. -/
partial def fillPremises (c : Search) (depth : Nat) (rule : Expr) (holes : Array Expr) : MetaM Expr := do
  for hole in holes do
    unless ← hole.mvarId!.isAssigned do
      let T ← instantiateMVars (← inferType hole)
      if (← isClass? T).isSome then unify hole (← synthInstance T)
  for hole in holes do
    unless ← hole.mvarId!.isAssigned do
      let T ← instantiateMVars (← inferType hole)
      if isAboutCircuits T then
        hole.mvarId!.assign (← forallTelescope T fun indices goal => do
          guard !goal.appFn!.hasExprMVar
          let proof ← find c depth goal.appFn!
          unify goal.appArg! (← inferType proof).appArg!
          mkLambdaFVars indices proof)
  for hole in holes do
    unless ← hole.mvarId!.isAssigned do
      let T ← instantiateMVars (← inferType hole)
      guard (!T.hasExprMVar && (← isProp T))
      unless ← hole.mvarId!.assumptionCore do
        let goal ← mkFreshExprSyntheticOpaqueMVar T
        hole.mvarId!.assign goal
        c.sideGoals.modify (·.push goal.mvarId!)
  return (← instantiateMVars (mkAppN rule holes)).headBeta

/-- Uses a rule whose conclusion is the target. -/
partial def byRule (c : Search) (depth : Nat) (rule target : Expr) : MetaM Expr := do
  let (holes, _, conclusion) ← forallMetaTelescope (← instantiateMVars (← inferType rule))
  unify conclusion.consumeMData.appFn! target
  fillPremises c depth rule holes

/-- Uses a known circuit, after computing its arguments. -/
partial def byComposition (c : Search) (depth tupleDepth : Nat) (fact target : Expr) : MetaM Expr := do
  let (holes, _, conclusion) ← forallMetaTelescope (← instantiateMVars (← inferType fact))
  let known := conclusion.consumeMData
  let input := target.getArg! 0
  guard !(known.getArg! 0).isMVar
  let arguments ← unknownTuple input (known.getArg! 0) tupleDepth
  guard (tupleDepth == 0 || arguments.isAppOf ``Prod.mk)
  let composite ← tidy (.lam `x input (mkApp (known.getArg! 4) arguments) .default)
  guard (sameHead composite.bindingBody!.eta target.appArg!.bindingBody!)
  unify (known.getArg! 1) (target.getArg! 1)
  unify composite target.appArg!
  let outer ← fillPremises c depth fact holes
  let arguments ← instantiateMVars arguments
  guard !arguments.hasExprMVar
  applyLemma `Complexity.HasCirc.comp target #[outer, ← find c depth (← targetFor target arguments)]

/-- Computes `value`, of type `T`, and then `body` from the input and this value. -/
partial def bySharing (c : Search) (depth : Nat) (target T value body : Expr) : MetaM Expr := do
  let first ← find c depth (← targetFor target value)
  guard !(isZero (← inferType first).appArg!)
  let both ← mkAppM ``Prod #[target.getArg! 0, T]
  let rest ← withLocalDeclD `p both fun p => do
    mkLambdaFVars #[p] (body.instantiate #[← mkAppM ``Prod.snd #[p], ← mkAppM ``Prod.fst #[p]])
  check rest
  let encoding ← synthInstance (mkApp (mkConst ``Bits) both)
  let second ← find c depth (mkApp5 (mkConst ``HasCirc) both (target.getArg! 1) encoding (target.getArg! 3) rest)
  applyLemma `Complexity.HasCirc.share target #[first, second]

/-- Tries all the ways in turn. -/
partial def byAnyWay (c : Search) (depth : Nat) (target : Expr) : MetaM Expr := do
  let input := target.getArg! 0
  let e := target.appArg!.bindingBody!
  let part (body : Expr) : MetaM Expr := do find c depth (← targetFor target body)
  if !e.hasLooseBVars then return ← applyLemma `Superlinear.Circ.const target #[e]
  if e == .bvar 0 then return ← applyLemma `Superlinear.Circ.id target #[]
  for fact in c.facts do
    if let some p ← attempt c (byRule c depth fact target) then return p
  for fact in c.facts do
    for tupleDepth in [0, 1, 2, 3, 4] do
      if let some p ← attempt c (byComposition c depth tupleDepth fact target) then return p
  if let .letE _ T value body _ := e then
    if let some p ← attempt c (bySharing c depth target T value body) then return p
    return ← find c depth (mkApp target.appFn! (.lam `x input (body.instantiate1 value) .default))
  if !e.isAppOf ``dite && (e.isBinding || e.getAppArgs.any fun a => a.isBinding || a.getAppArgs.any (·.isBinding)) then
    let stuckAt ← c.stuckAt.get
    let candidates ← withLocalDeclD `x input fun x => do
      let e := e.instantiate1 x
      (loopInvariants x e false #[]).mapM fun t => do
        let T ← inferType t
        withLocalDeclD `y T fun y =>
          return (T, t.abstract #[x], (e.replace fun s => if s == t then some y else none).abstract #[x, y])
    for (T, value, body) in candidates do
      if let some p ← attempt c (bySharing c depth target T value body) then return p
    c.stuckAt.set stuckAt
  if e.isLambda then
    let p ← byRule c depth (mkConst `Complexity.HasCirc.pi) target
    return (← attempt c (applyLemma `Complexity.HasCirc.pi_const target #[p.appArg!] true)).getD p
  for (key, rule) in c.rules do
    if key == symbol e then
      if let some p ← attempt c (byRule c depth rule target) then return p
  if let .app array index := e then
    if array.hasLooseBVars then
      if let some p ← attempt c (do
        if index.hasLooseBVars then applyLemma `Complexity.HasCirc.lookup target #[← part array, ← part index]
        else applyLemma `Superlinear.Circ.entry target #[← part array, index]) then return p
  if (← c.stuckAt.get).isNone then c.stuckAt.set (some (← addMessageContext m!"{target.appArg!}"))
  failure

/-- Finds a circuit for the target. -/
partial def find (c : Search) (depth : Nat) (target : Expr) : MetaM Expr := do
  guard (depth < 60)
  let f ← tidy (.lam `x (target.getArg! 0) (mkApp target.appArg! (.bvar 0)) .default)
  let proof ← byAnyWay c (depth + 1) (mkApp target.appFn! (f.updateLambdaE! f.bindingDomain! f.bindingBody!.eta))
  let size := (← instantiateMVars (← inferType proof)).consumeMData.appArg!.headBeta
  mkExpectedTypeHint proof (mkApp target (if isZero size then mkNatLit 0 else size))

end

/-- Finds a circuit, and leaves the comparison of the sizes and the side conditions. -/
elab "find_circuit" "[" terms:term,* "]" : tactic =>
    withMainContext <| withOptions (synthInstance.maxSize.set · 4096) do
  let goal ← getMainGoal
  let T ← whnfR (← instantiateMVars (← goal.getType))
  unless T.isAppOfArity ``HasCirc 6 do throwError "gates: the goal is not of the form HasCirc f s"
  let mut facts := #[]
  for t in terms.getElems do
    facts := facts.push <| ← runTermElab (mayPostpone := false) <| withNewMCtxDepth do
      let e ← Term.elabTerm t none
      Term.synthesizeSyntheticMVars (postpone := .no) (ignoreStuckTC := true)
      let fact := (← abstractMVars (← instantiateMVars e)).expr
      modifyThe Term.State fun s => { s with pendingMVars := [] }
      return fact
  for h in ← getLCtx do
    if !h.isImplementationDetail && isAboutCircuits (← instantiateMVars h.type) then facts := facts.push h.toExpr
  let rules ← (← labelled `gate_rule).mapM fun name => do
    return (symbol ((← getConstInfo name).type.getForallBody.getArg! 4).bindingBody!, mkConst name)
  let c : Search := { facts, rules, sideGoals := ← IO.mkRef #[], stuckAt := ← IO.mkRef none }
  let some proof ← attempt c (find c 0 T.appFn!) | throwError "gates: no rule for{indentD ((← c.stuckAt.get).getD "?")}"
  let count := (← inferType proof).appArg!
  let comparison ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``LE.le #[count, T.appArg!])
  if T.appArg!.getAppFn.isMVar then unify T.appArg! count
  goal.assign (← applyLemma `Complexity.HasCirc.mono T.appFn! #[proof, comparison] true)
  replaceMainGoal (comparison.mvarId! :: (← c.sideGoals.get).toList)

end Superlinear.GateCounting
