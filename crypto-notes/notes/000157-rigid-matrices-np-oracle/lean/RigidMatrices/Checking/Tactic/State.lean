import RigidMatrices.Checking.Tactic.Terms

/-!
# The tactic `checkable`: its rules and its memory

Rules are filed by their judgment and by the head symbol of their subject. Nothing here has to be trusted.
-/

namespace RigidMatrices.Tactic

open Lean Meta

/-- A rule, a hypothesis, an equation or an inequality. -/
structure Rule where
  proof : MetaM Expr
  /-- The number of arguments of the head symbol. -/
  arity : Nat
  /-- Whether it is about one particular context. -/
  fact : Bool

/-- What the search may use, and where it stands. -/
structure Search where
  /-- The rules, by the judgment (or `Eq`, or `LE.le`) and the head symbol. -/
  rules : Std.HashMap (Name × Name) (List Rule) := {}
  /-- The definitions from the libraries that may be unfolded. -/
  unfold : NameSet := {}
  /-- The goals on sizes that led to the present one. -/
  pending : List Expr := []
  depth : Nat := 0

/-- The goals that are left to the user, and those that need not be tried again. -/
structure Progress where
  left : Array MVarId := #[]
  proved : Std.HashMap Expr Expr := {}
  failed : Std.HashSet Expr := {}

abbrev SearchM := ReaderT Search (StateRefT Progress MetaM)

/-- The statement that `proof` proves. -/
def statement (proof : Expr) : MetaM Expr := return (← instantiateMVars (← inferType proof)).consumeMData

/-- Files a rule, if it is of any use. -/
def Search.add (s : Search) (proof : MetaM Expr) : MetaM Search := withNewMCtxDepth do
  forallTelescope (← statement (← proof)) fun xs t => do
    let file (kind : Name) (b : Expr) (fact : Bool) : MetaM Search := do
      let b ← simplifyHead (if fact then b.eta else b)
      let key := (kind, headKey b)
      return { s with rules := s.rules.insert key (⟨proof, b.getAppNumArgs, fact⟩ :: s.rules.getD key []) }
    let t := t.consumeMData
    if t.isAppOfArity ``Eq 3 || t.isAppOfArity ``Iff 2 then return ← file ``Eq t.appFn!.appArg! false
    if t.isAppOfArity ``LE.le 4 || t.isAppOfArity ``LT.lt 4 then return ← file ``LE.le t.appFn!.appArg! false
    let t ← whnfR t
    let some shape := shape? t | return s
    withLocalDeclD `γ (t.getArg! 0) fun x =>
      file shape.name ((t.getArg! shape.subject).beta #[x]) !(xs.contains (t.getArg! 0))

/-- The rules that may apply to `b`, latest first. -/
def rulesFor (kind : Name) (b : Expr) : SearchM (List Rule) := return (← read).rules.getD (kind, headKey b) []

/-! ## Backtracking -/

/-- Runs `x`, and undoes its effects if it fails. -/
def attempt (x : SearchM Expr) : SearchM (Option Expr) := do
  let (saved, size) := (← Meta.saveState, (← get).left.size)
  try return some (← x) catch reason =>
    trace[Meta.debug] "undone: {reason.toMessageData}"
    saved.restore
    modify fun p => { p with left := p.left.shrink size }
    return none

/-- Runs `x`, and fails if it leaves a goal to the user. -/
def completely (x : SearchM Expr) : SearchM Expr := do
  let size := (← get).left.size
  let proof ← x
  guard ((← get).left.size == size)
  return proof

/-- Leaves `t` to the user. -/
def leave (t : Expr) : SearchM Expr := do
  let g ← mkFreshExprSyntheticOpaqueMVar t
  modify fun p => { p with left := p.left.push g.mvarId! }
  return g

/-! ## Equations and inequalities -/

/-- Finds those instances among `ms` whose types are known. -/
def synthesize (ms : Array Expr) (kinds : Array BinderInfo) : MetaM Unit := do
  for m in ms, kind in kinds do
    if kind.isInstImplicit && !(← m.mvarId!.isAssigned) then
      let type ← instantiateMVars (← inferType m)
      unless type.hasExprMVar do m.mvarId!.assign (← synthInstance type)

/-- Matches the left side of an equation or inequality with `b`, and returns the right side and the proof. -/
def Rule.matchLeft (r : Rule) (b : Expr) : MetaM (Expr × Expr) := do
  let e ← r.proof
  let (ms, kinds, t) ← forallMetaTelescope (← statement e)
  let t := t.consumeMData
  guard (← withReducibleAndInstances (isDefEq t.appFn!.appArg! b))
  synthesize ms kinds
  let mut proof ← instantiateMVars (mkAppN e ms)
  guard !proof.hasExprMVar
  if t.isAppOf ``Iff then proof ← mkPropExt proof
  if t.isAppOf ``LT.lt then proof ← mkAppM ``Nat.le_of_lt #[proof]
  return (← instantiateMVars t.appArg!, proof)

/-- An equal term with a simpler head, and the proof of equality unless it holds by definition. -/
partial def rewriteHead? (b : Expr) (equations : Bool) : SearchM (Option (Expr × Option Expr)) := do
  if equations then
    for r in ← rulesFor ``Eq b do
      if let some (b', eq) ← (observing? (r.matchLeft b) : MetaM _) then return some (b', eq)
  if b.isAppOfArity ``Not 1 then
    let some (p, eq) ← rewriteHead? b.appArg! equations | return none
    return some (mkNot p, ← eq.mapM (mkCongrArg b.appFn! ·))
  if let some b' ← unfoldHead? (← read).unfold b then return some (b', none)
  return (← conjunction? b).map fun (b', eq) => (b', eq)

end RigidMatrices.Tactic
