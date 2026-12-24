import PolynomialFactoring.Rank.Invariant
import PolynomialFactoring.Tactic.Attribute

/-!
# The tactic `determined`

It proves `M.Determines b a` for tuples `b` and `a`. It starts from the entries of `b` and adds whatever follows from
the hypotheses `M.Determines _ _`, or by applying a map that is known to be invariant.
-/

theorem PolynomialFactoring.Coloring.InvariantMap.determines_pair {Ω A B C : Type} [Fintype Ω] [Coding Ω A] [Coding Ω B]
    [Coding Ω C] {M : Coloring Ω} [M.Short 11 A] [M.Short 11 B] [M.Short 11 C] {b : B} {f : A → C}
    (h : M.InvariantMap b f) (a : A) : M.Determines (a, b) (f a) :=
  (h.mono (Determines.refl M (a, b)).snd).determines (Determines.refl M (a, b)).fst

section

namespace PolynomialFactoring.Tactic

open Lean Meta Elab Tactic Coloring

/-- Reduces applied functions and projections of pairs. -/
def tidy (e : Expr) : MetaM Expr := do
  Meta.transform (← instantiateMVars e) (post := fun e => do
    if e.isHeadBetaTarget then return .visit e.headBeta
    match e with
    | .mdata _ e => return .done e
    | .letE _ _ v b _ => return .visit (b.instantiate1 v)
    | .proj ``Prod i p => return .visit (← mkAppM (if i == 0 then ``Prod.fst else ``Prod.snd) #[p])
    | _ =>
      if (e.isAppOf ``Prod.fst || e.isAppOf ``Prod.snd) && 3 ≤ e.getAppNumArgs then
        let args := e.getAppArgs
        if args[2]!.isAppOfArity ``Prod.mk 4 then
          return .visit (mkAppN (args[2]!.getArg! (if e.isAppOf ``Prod.fst then 2 else 3)) (args.extract 3))
      return .done e)

/-- The two entries of `e`, if its type is a product. -/
def entries? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  if e.isAppOfArity ``Prod.mk 4 then return some (e.getArg! 2, e.getArg! 3)
  unless (← whnfR (← inferType e)).isAppOfArity ``Prod 2 do return none
  return some (← mkAppM ``Prod.fst #[e], ← mkAppM ``Prod.snd #[e])

/-- A tuple of metavariables of the given type. -/
partial def pattern (type : Expr) : MetaM Expr := do
  let type ← whnfR type
  unless type.isAppOfArity ``Prod 2 do return ← mkFreshExprMVar type
  let (A, B) := (type.getArg! 0, type.getArg! 1)
  return mkApp4 (mkConst ``Prod.mk [0, 0]) A B (← pattern A) (← pattern B)

/-- The proofs of the parts of a conjunction. -/
partial def conjuncts (h : Expr) : MetaM (Array Expr) := do
  unless (← instantiateMVars (← inferType h)).cleanupAnnotations.headBeta.isAppOfArity ``And 2 do return #[h]
  return (← conjuncts (← mkAppM ``And.left #[h])) ++ (← conjuncts (← mkAppM ``And.right #[h]))

/-- The hypotheses, the latest first. -/
def hypotheses : MetaM (Array Expr) := do
  let mut result := #[]
  for decl in ← getLCtx do
    if !decl.isImplementationDetail && (← isProp decl.type) then result := (← conjuncts decl.toExpr) ++ result
  return result

/-- Those of the facts whose conclusion is the predicate `name`. -/
def about (name : Name) (facts : Array Expr) : MetaM (Array Expr) :=
  facts.filterM fun h => return (← tidy (← inferType h)).getForallBody.isAppOf name

/-- Looks for a fact `name M c f` such that `e` is `f t`, and passes its proof, `c` and `t` to `use`. The variable
`bound` may occur only in `t`. -/
def withFact {α : Type} (name : Name) (M : Expr) (facts : Array Expr) (e : Expr) (bound : Option Expr)
    (use : Expr → Expr → Expr → MetaM α) : MetaM (Option α) := do
  let mut failure := none
  let tagged ← (← labelled `invariant).filterM fun n => return (← getConstInfo n).type.getForallBody.isAppOf name
  for fact in facts ++ (← tagged.mapM mkConstWithFreshMVarLevels) do
    let saved ← Meta.saveState
    let (args, kinds, statement) ← forallMetaTelescope (← instantiateMVars (← inferType fact)).cleanupAnnotations
    let statement := statement.cleanupAnnotations.headBeta
    let (c, f) := (statement.getRevArg! 1, statement.getRevArg! 0)
    let t ← pattern (statement.getArg! 1)
    let value ← tidy (mkApp f t)
    let applies : MetaM Bool := withReducibleAndInstances do
      let fits : MetaM Bool := match value, e with
        | .app tuple@(.mvar _) i, .app u j => isDefEq i j <&&> isDefEq tuple u
        | _, _ => pure (!value.isMVar && value.toHeadIndex == e.toHeadIndex) <&&> isDefEq value e
      unless ← isDefEq (statement.getRevArg! 2) M <&&> fits do return false
      let statement ← instantiateMVars statement
      return !bound.any (·.occurs statement)
    if ← applies then
      try
        if (← instantiateMVars c).isMVar then discard (isDefEq c (mkConst ``Unit.unit))
        for arg in args, kind in kinds do
          unless ← arg.mvarId!.isAssigned do
            if kind.isInstImplicit then arg.mvarId!.assign (← synthInstance (← inferType arg))
            else if ← isProof arg then arg.mvarId!.assumption
        return some (← use (← instantiateMVars (mkAppN fact args)) (← tidy c) (← tidy t))
      catch exception => failure := failure <|> some exception
    saved.restore
  if let some exception := failure then throw exception
  return none

/-- A fact `M.Determines source target`, with the sets of entries of both tuples as bit masks. -/
structure Clause where
  (source target proof : Expr)
  (needs gives : Nat)

/-- The entries that have been seen, and the clauses between them. -/
structure Table where
  M : Expr
  maps : Array Expr
  seen : Array (Expr × Nat) := #[]
  count : Nat := 0
  clauses : Array Clause := #[]

/-- The set of entries of a tuple. A value of an invariant map comes with the clause that its argument determines it. -/
partial def mask (e : Expr) : StateRefT Table MetaM Nat := do
  for (e', m) in (← get).seen do
    if e' == e then return m
  let parts ← entries? e
  if parts.isNone && !e.isFVar then
    for (e', m) in (← get).seen do
      if e'.toHeadIndex == e.toHeadIndex && (← withReducibleAndInstances (isDefEq e e')) then return m
  let m ← match parts with
    | some (x, y) => pure ((← mask x) ||| (← mask y))
    | none =>
      if (← whnfR (← inferType e)).isConstOf ``PUnit then pure 0
      else modifyGet fun s => (1 <<< s.count, { s with count := s.count + 1 })
  modify fun s => { s with seen := s.seen.push (e, m) }
  if e.isAppOfArity ``Prod.fst 3 || e.isAppOfArity ``Prod.snd 3 then discard (mask e.appArg!)
  else if e.isApp && !e.isAppOfArity ``Prod.mk 4 then
    let s ← get
    let found ← observing? (m := MetaM) <| withFact ``InvariantMap s.M s.maps e none fun h c t =>
      return (← mkAppM ``Prod.mk #[t, c], ← mkAppM ``InvariantMap.determines_pair #[h, t])
    if let some (some (source, proof)) := found then
      let needs ← mask source
      modify fun s => { s with clauses := s.clauses.push { source, target := e, proof, needs, gives := m } }
  return m

/-- The table of the given facts. -/
def Table.of (M : Expr) (facts : Array Expr) : MetaM Table := do
  let fill : StateRefT Table MetaM Unit := do
    for proof in ← about ``Determines facts do
      let type ← tidy (← inferType proof)
      if type.isForall then continue
      unless ← withReducible (isDefEq (type.getRevArg! 2) M) do continue
      let (source, target) := (type.getRevArg! 1, type.getRevArg! 0)
      let clause := { source, target, proof, needs := ← mask source, gives := ← mask target }
      modify fun s => { s with clauses := s.clauses.push clause }
  return (← fill.run { M, maps := ← about ``InvariantMap facts }).2

/-- All the entries that a set of entries determines. -/
partial def Table.closure (table : Table) (m : Nat) : Nat :=
  let more := table.clauses.foldl (fun m c => if c.needs &&& m == c.needs then m ||| c.gives else m) m
  if more == m then m else table.closure more

/-- Entries, each with a way to prove that it is determined. -/
abbrev Known := Array (Nat × MetaM Expr)

partial def learn (known : Known) (e : Expr) (proof : MetaM Expr) : StateRefT Table MetaM Known := do
  let some (x, y) ← entries? e | return known.push (← mask e, proof)
  learn (← learn known x (do mkAppM ``Determines.fst #[← proof])) y (do mkAppM ``Determines.snd #[← proof])

partial def assemble (known : Known) (b e : Expr) : StateRefT Table MetaM (MetaM Expr) := do
  if let some (x, y) ← entries? e then
    let (first, second) := (← assemble known b x, ← assemble known b y)
    return do mkAppM ``Determines.pair #[← first, ← second]
  let m ← mask e
  if m == 0 then return mkAppM ``Determines.unit #[(← get).M, b, e]
  let some (_, proof) := known.find? (·.1 == m) | throwError "cannot show that {b} determines {e}"
  return proof

/-- A proof of `M.Determines b a`. -/
def determines (b a : Expr) : StateRefT Table MetaM Expr := do
  let mut m ← mask b
  discard (mask a)
  let table ← get
  let mut known ← learn #[] b (mkAppM ``Determines.refl #[table.M, b])
  for _ in table.clauses do
    let some c := table.clauses.find? fun c => c.needs &&& m == c.needs && c.gives &&& m != c.gives | break
    let source ← assemble known b c.source
    known ← learn known c.target (do mkAppM ``Determines.trans #[← source, c.proof])
    m := m ||| c.gives
  mkExpectedTypeHint (← (← assemble known b a)) (← mkAppM ``Determines #[table.M, b, a])

/-- The terms in square brackets. -/
def given (terms : Option (Syntax.TSepArray `term ",")) : TacticM (Array Expr) :=
  (terms.map (·.getElems)).getD #[] |>.flatMapM fun t => do conjuncts (← elabTerm t none)

/-- Proves `M.Determines b a` from the hypotheses and the facts in brackets. -/
syntax "determined" (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| determined $[[$terms,*]]?) => withMainContext do
    let goal ← tidy (← getMainTarget)
    unless goal.isAppOf ``Determines do throwError "the goal is not of the form M.Determines b a"
    let table ← Table.of (goal.getRevArg! 2) ((← given terms) ++ (← hypotheses))
    closeMainGoal `determined (← (determines (goal.getRevArg! 1) (goal.getRevArg! 0)).run' table)

end PolynomialFactoring.Tactic
