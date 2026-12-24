import RigidMatrices.Checking.Basic

/-!
# The tactic `checkable`: goals and terms

A goal is a *judgment*, such as `Checks` or `Reads`, about a *subject*, which is a function on a context. This file
takes goals apart. Nothing here has to be trusted.
-/

namespace RigidMatrices.Tactic

open Lean Meta

/-! ## Judgments -/

/-- The positions of the arguments of a judgment. The first two are always the context and its instance. -/
structure Shape where
  name : Name
  subject : Nat
  slack : Option Nat := none
  cost : Option Nat := none
  /-- An argument that the tactic works out. -/
  output : Option Nat := none
  /-- A judgment on sizes, for which the subject can be replaced by a bound. -/
  size : Bool := false

/-- The shape of `t`, if it is a judgment. -/
def shape? (t : Expr) : Option Shape :=
  let name := t.getAppFn.constName
  match name with
  | ``Checks => some { name, subject := 4, slack := some 2, cost := some 3 }
  | ``Reads => some { name, subject := 6, slack := some 2, cost := some 3 }
  | ``AtMost => some { name, subject := 4, slack := some 2, cost := some 3, size := true }
  | ``Guessable => some { name, subject := 3, slack := some 2 }
  | ``Enumerated => some { name, subject := 4, slack := some 2, output := some 3 }
  | ``HasExponent => some { name, subject := 3, output := some 2, size := true }
  | ``Logarithmic => some { name, subject := 2, size := true }
  | `RigidMatrices.Listed => some { name, subject := t.getAppNumArgs - 1, output := some (t.getAppNumArgs - 2) }
  | _ => none

/-- If a premise of this kind fails, the next rule is tried. -/
def Shape.isGuard (s : Shape) : Bool := s.name != ``Checks && s.name != ``Reads

/-- The factors that the judgment `t` ignores. -/
def Shape.slackOf (s : Shape) (t : Expr) : Expr := (s.slack.map (t.getArg! ·)).getD (.const ``Slack.polylog [])

/-- The application `t`, with `a` as its argument number `i`. -/
def setArg (t : Expr) (i : Nat) (a : Expr) : Expr := mkAppN t.getAppFn (t.getAppArgs.set! i a)

/-- The constant function on `Γ`. -/
def constantly (Γ : Expr) (n : Nat) : Expr := .lam `γ Γ (mkNatLit n) .default

/-- `logOrder γ`, for an element `γ` of the context of the judgment `t`. -/
def orderOf (t γ : Expr) : Expr := mkApp3 (.const ``Context.logOrder []) (t.getArg! 0) (t.getArg! 1) γ

/-! ## Subjects -/

/-- The symbol by which rules are found. A negation is filed under what it negates. -/
def headKey (b : Expr) : Name :=
  let b := b.consumeMData.headBeta
  let head (b : Expr) : Name := match b.consumeMData.headBeta.getAppFn with
    | .const c _ => c
    | .fvar x => x.name
    | .forallE .. => `forall
    | .lam .. => `fun
    | _ => .anonymous
  if b.isAppOfArity ``Not 1 then .str (head b.appArg!) "not" else head b

/-- Reduces the head of a term, without unfolding definitions. -/
partial def simplifyHead (b : Expr) : MetaM Expr := do
  let b := b.consumeMData.headBeta
  let args := b.getAppArgs
  match b.getAppFn with
  | .mdata _ f => simplifyHead (mkAppN f args)
  | .letE _ _ v body _ => simplifyHead ((body.instantiate1 v).beta args)
  | .proj s i x =>
    let some fn := (getStructureInfo? (← getEnv) s).bind (·.getProjFn? i) | return b
    let type ← whnf (← inferType x)
    simplifyHead (mkAppN (mkApp (mkAppN (.const fn type.getAppFn.constLevels!) type.getAppArgs) x) args)
  | .const c _ =>
    if c == ``Not && args.size == 1 then return mkNot (← simplifyHead args[0]!)
    if let some info ← getProjectionFnInfo? c then
      if info.fromClass || args.size ≤ info.numParams then return b
      let x ← simplifyHead args[info.numParams]!
      if x.isAppOf info.ctorName then
        if let some r ← projectCore? x info.i then return ← simplifyHead (r.beta (args.extract (info.numParams + 1)))
      return setArg b info.numParams x
    if let .reduced r ← withReducible (reduceMatcher? b) then return ← simplifyHead r
    return b
  | _ => return b

/-- Unfolds the head, if it is an abbreviation, a definition of this project that is not recursive, or one of
`allowed`. -/
def unfoldHead? (allowed : NameSet) (b : Expr) : MetaM (Option Expr) := do
  match b.getAppFn with
  | .fvar x => return (← x.getValue?).map (·.beta b.getAppArgs)
  | .const c _ =>
    if (← isMatcher c) || (← isProjectionFn c) || (← isRecursiveDefinition c) then return none
    let env ← getEnv
    let ours := (env.getModuleIdxFor? c).all fun i => env.header.moduleNames[i.toNat]!.getRoot == `RigidMatrices
    unless ours || allowed.contains c || (← isReducible c) do return none
    unfoldDefinition? b
  | _ => return none

/-- Unifies two functions on a context. The types among the arguments of their common head go first, so that they are
known before the terms that depend on them. -/
def unifySubjects (Γ pattern subject : Expr) : MetaM Bool := withLocalDeclD `γ Γ fun x => do
  let (p, b) := (pattern.beta #[x], subject.beta #[x])
  if p.getAppFn.isConst && b.isAppOfArity p.getAppFn.constName p.getAppNumArgs then
    for a in p.getAppArgs, a' in b.getAppArgs do
      if ← isTypeFormer a' then discard (isDefEq a a')
  isDefEq p b

/-! ## Contexts -/

/-- Whether `b` is a component of the bound variable. -/
partial def isComponent (b : Expr) : Bool :=
  b.isBVar ||
    [``Sigma.fst, ``Sigma.snd, ``Subtype.val, ``Prod.fst, ``Prod.snd].any (b.isAppOfArity · 3) && isComponent b.appArg!

/-- Replaces `x.1` by `x`, where `x` is the bound variable `d`, if `x` occurs in no other way. -/
partial def strip (first : Name) (d : Nat) (e : Expr) : Option Expr :=
  if !e.hasLooseBVar d then some e else
  match e.headBeta with
  | .app f a =>
    if a == .bvar d && f.isAppOfArity first 2 then some a else return .app (← strip first d f) (← strip first d a)
  | .proj s i a => if a == .bvar d && i == 0 then some a else return .proj s i (← strip first d a)
  | .lam n t b i => return .lam n (← strip first d t) (← strip first (d + 1) b) i
  | .forallE n t b i => return .forallE n (← strip first d t) (← strip first (d + 1) b) i
  | .mdata _ e => strip first d e
  | e => if e.hasLooseBVar d then none else some e

/-- If the context with the instance `inst` was obtained by adding a variable or a promise: the smaller context, its
instance, and the projection. -/
def smaller? (inst : Expr) : Option (Expr × Expr × Expr) :=
  match inst.getAppFn.constName, inst.getAppArgs with
  | ``Context.sigma, #[Γ, inst, D, _] => some (Γ, inst, mkApp2 (.const ``Sigma.fst [0, 0]) Γ D)
  | ``Context.subtype, #[Γ, inst, p] => some (Γ, inst, mkApp2 (.const ``Subtype.val [1]) Γ p)
  | ``Context.prod, #[α, _, Γ, inst] => some (Γ, inst, mkApp2 (.const ``Prod.fst [0, 0]) Γ α)
  | _, _ => none

/-- An element of a context whose components are to be found by unification. With `deep`, each added variable is split
into its components too. -/
partial def unknownInput (deep : Bool) (Γ : Expr) : MetaM Expr := do
  let type ← whnfR Γ
  unless type.isAppOfArity ``Sigma 2 || type.isAppOfArity ``Prod 2 do return ← mkFreshExprMVar Γ
  let a ← unknownInput deep (type.getArg! 0)
  let added := if type.isAppOf ``Sigma then (type.getArg! 1).beta #[a] else type.getArg! 1
  let b ← if deep then unknownInput deep added else mkFreshExprMVar added
  return mkAppN (.const (type.getAppFn.constName ++ `mk) type.getAppFn.constLevels!) (type.getAppArgs ++ #[a, b])

/-- Replaces `logOrder x` by its definition, wherever the context is known. -/
def plainOrder (e : Expr) : MetaM Expr := Meta.transform e (pre := fun e => do
  unless e.isAppOfArity ``Context.logOrder 3 do return .continue
  let some unfolded ← unfoldProjInst? e | return .done e
  return .visit unfolded.headBeta)

/-! ## Structures -/

/-- The map `φ`, if the type is stored as `Data.comap φ`. -/
def fields? (type : Expr) : MetaM (Option Expr) := observing? do
  let some inst ← whnfUntil (← synthInstance (mkApp (.const ``Data []) type)) ``Data.comap | failure
  return inst.appArg!

/-- The projection of `whole` that selects `wanted` from the nested pair `tuple`. -/
partial def select? (wanted tuple whole : Expr) : MetaM (Option Expr) := do
  if tuple.isAppOfArity ``Prod.mk 4 || tuple.isAppOfArity ``Sigma.mk 4 then
    let type := tuple.getAppFn.constName.getPrefix
    if let some r ← select? wanted (tuple.getArg! 2) (← mkAppM (type ++ `fst) #[whole]) then return r
    return ← select? wanted (tuple.getArg! 3) (← mkAppM (type ++ `snd) #[whole])
  return if ← withReducible (isDefEq tuple wanted) then some whole else none

/-- A structure that is a proposition, as the conjunction of its fields, with the proof that the two are equal. -/
def conjunction? (p : Expr) : MetaM (Option (Expr × Expr)) := observing? do
  let .const c levels := p.getAppFn | failure
  guard (isStructure (← getEnv) c && c != ``And && (← isProp p))
  let ctor := getStructureCtor (← getEnv) c
  let (q, forward) ← withLocalDeclD `h p fun h => do
    let fields ← (getStructureFields (← getEnv) c).mapM (mkProjection h)
    let all ← fields.foldrM (fun a b => mkAppM ``And.intro #[a, b]) (.const ``True.intro [])
    let q ← inferType all
    guard !(q.containsFVar h.fvarId!)
    return (q, ← mkLambdaFVars #[h] all)
  let backward ← withLocalDeclD `h q fun h => do
    let mut rest := h
    let mut proof := mkAppN (.const ctor.name levels) p.getAppArgs
    for _ in [0:ctor.numFields] do
      proof := proof.app (.proj ``And 0 rest)
      rest := .proj ``And 1 rest
    mkLambdaFVars #[h] proof
  return (q, ← mkPropExt (mkApp4 (.const ``Iff.intro []) p q forward backward))

end RigidMatrices.Tactic
