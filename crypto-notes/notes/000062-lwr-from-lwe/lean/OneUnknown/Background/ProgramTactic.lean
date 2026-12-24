import OneUnknown.Background.ProgramRules

/-!
# A tactic that writes programs

`program` proves `Program`, `Runs` or `Computes` by following the syntax of the term, unfolding definitions as it goes.
It leaves the inequalities between the cost it found and the cost that was claimed. `cost` proves such an inequality by
comparing the coefficients of two polynomials.

A rule is a theorem such as `Computes q (fun x => x.1 *ᵥ x.2) c`. The tactic uses those in the namespace
`OneUnknown.Rule` and those it is given.
-/

namespace OneUnknown.ProgramTactic
open Lean Meta Elab Tactic

/-- Reduce applications of functions, and components of explicit pairs. -/
def tidy (e : Expr) : MetaM Expr := do
  Core.transform (← instantiateMVars e) (post := fun e => do
    if e.isHeadBetaTarget false then return .visit e.headBeta
    let args := e.getAppArgs
    if args.size ≥ 3 && args[2]!.isAppOfArity ``Prod.mk 4 then
      if e.isAppOf ``Prod.fst then return .visit (mkAppN (args[2]!.getArg! 2) args[3:])
      if e.isAppOf ``Prod.snd then return .visit (mkAppN (args[2]!.getArg! 3) args[3:])
    return .done e.consumeMData)

/-- A tuple of holes, nested as deeply as `body` takes `x` apart. -/
partial def holes (x body : Expr) : MetaM Expr := do
  let part (n : Name) := body.find? fun e => e.isAppOfArity n 3 && e.appArg! == x
  match part ``Prod.fst, part ``Prod.snd with
  | some a, some b => mkAppM ``Prod.mk #[← holes a body, ← holes b body]
  | _, _ => mkFreshExprMVar (← inferType x)

/-- Whether `e` only names a part of the input. -/
partial def isPart (e : Expr) : Bool :=
  e.isFVar || (e.isAppOfArity ``Prod.fst 3 || e.isAppOfArity ``Prod.snd 3) && isPart e.appArg!

/-- The function that a judgement is about. -/
def subject (target : Expr) : Expr := target.getRevArg! (if target.isAppOf ``Program then 2 else 1)

def modulus (target : Expr) : Expr := if target.isAppOf ``Program then target.getArg! 0 else target.getRevArg! 2

def pureLaw (e : Expr) : MetaM Expr := mkAppM ``Law.pure #[e]

mutual

/-- Fill in the instances and hypotheses of a rule. -/
partial def finish (rules : Array Expr) (args : Array Expr) : MetaM Unit := do
  for a in args do
    let a ← instantiateMVars a
    if a.isMVar then
      let type ← instantiateMVars (← inferType a)
      if (← isClass? type).isSome then a.mvarId!.assign (← synthInstance type)
      else if ← isProp type then build rules a.mvarId!

/-- Apply a theorem, some of whose arguments are given by name. -/
partial def use (rules : Array Expr) (goal : MVarId) (name : Name) (given : List (Name × Expr) := []) : MetaM Unit :=
  goal.withContext do
    let rule ← mkConstWithFreshMVarLevels name
    let type ← inferType rule
    let (args, _, conclusion) ← forallMetaTelescope type
    for (n, value) in given do
      unless ← isDefEq args[type.getForallBinderNames.idxOf n]! value do throwError "{name} does not accept {value}"
    unless ← isDefEq conclusion (← goal.getType) do throwError "{name} does not prove {← goal.getType}"
    goal.assign (mkAppN rule args)
    finish rules args

/-- Try to read `body`, which depends on `xs`, as a use of one of the rules. -/
partial def useRule (rules : Array Expr) (goal : MVarId) (kind : Name) (xs : Array Expr) (body : Expr) :
    MetaM Bool := do
  for rule in rules do
    let type ← instantiateMVars (← inferType rule)
    unless type.getForallBody.consumeMData.isAppOf kind do continue
    let saved ← Meta.saveState
    let (args, _, conclusion) ← goal.withContext (forallMetaTelescope type)
    let f := (subject conclusion.consumeMData).beta xs.pop
    let input ← forallBoundedTelescope (← inferType f) (some 1) fun y _ => do holes y[0]! (← tidy (f.beta y))
    let pattern ← tidy (f.beta #[input])
    if ← pure (pattern.getAppNumArgs == body.getAppNumArgs && pattern.toHeadIndex == body.toHeadIndex) <&&>
        withReducibleAndInstances (isDefEq pattern body) then
      discard <| isDefEq (modulus conclusion.consumeMData) (modulus (← goal.getType))
      finish rules args
      use rules goal (kind ++ `comp) [(`f, ← mkLambdaFVars #[xs.back!] (← instantiateMVars input)),
        (if kind == ``Program then `hW else `hg, mkAppN rule args)]
      return true
    saved.restore
  return false

/-- Build a program for `body`. The last of `xs` is the input; before it stands the solver, if there is one. -/
partial def buildBody (rules : Array Expr) (goal : MVarId) (xs : Array Expr) (body : Expr) : MetaM Unit := do
  let body ← tidy body
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  let kind := target.getAppFn.constName!
  let x := xs.back!
  let position := target.getAppNumArgs - (if kind == ``Program then 3 else 2)
  let target := mkAppN target.getAppFn (target.getAppArgs.set! position (← mkLambdaFVars xs body))
  let goal ← goal.replaceTargetDefEq target
  let continueWith := buildBody rules goal xs
  let mentions (y e : Expr) := e.containsFVar y.fvarId!
  let share (value : Expr) (rest : Expr) : MetaM Unit := do
    if kind != ``Computes then continueWith (← mkAppM ``Law.bind #[← pureLaw value, rest])
    else use rules goal ``Computes.share [(`f, ← mkLambdaFVars xs value), (`g, ← mkLambdaFVars xs rest)]
  if kind == ``Program then
    unless mentions xs[0]! body do return ← use rules goal ``Runs.program [(`f, ← mkLambdaFVars #[x] body)]
    if body.getAppFn == xs[0]! then return ← use rules goal ``Program.ask
  if kind == ``Computes then
    if body == x then return ← use rules goal ``Computes.input
    unless mentions x body do
      return ← use rules goal
        (if (← whnfR (← inferType body)).isConstOf ``Bool then ``Computes.constBit else ``Computes.const)
    if body.isLambda then return ← use rules goal ``Computes.array [(`f, ← mkLambdaFVars xs body)]
  if let .letE n type value rest _ := body then return ← share value (.lam n type rest .default)
  match_expr body with
  | Bind.bind _ _ _ _ μ f => continueWith (← mkAppM ``Law.bind #[μ, f])
  | Pure.pure _ _ _ a => continueWith (← pureLaw a)
  | Law.bind _ _ _ _ => use rules goal (kind ++ `bind)
  | Law.map _ _ _ _ => continueWith (← unfoldDefinition body)
  | Law.pure _ _ => use rules goal ``Computes.runs
  | Law.pi _ _ _ _ => use rules goal ``Runs.pi
  | Prod.mk _ _ _ _ => use rules goal ``Computes.pair
  | Prod.fst _ _ a => use rules goal ``Computes.fst [(`f, ← mkLambdaFVars xs a)]
  | Prod.snd _ _ a => use rules goal ``Computes.snd [(`f, ← mkLambdaFVars xs a)]
  | _ =>
    if ← useRule rules goal kind xs body then return
    if kind == ``Runs && !mentions x body then
      let type ← whnfR (← whnfR (← inferType body)).appArg!
      if type.isAppOf ``ZMod then return ← use rules goal ``Runs.residue
      if type.isConstOf ``Bool then return ← use rules goal ``Runs.bit
      if body.isAppOf ``unif then return ← use rules goal ``Runs.uniform
    let (head, args) := (body.getAppFn, body.getAppArgs)
    if head == x || (← inferType head).getNumHeadForalls < args.size then
      if mentions x body.appArg! then throwError "the index is not fixed in{indentExpr body}"
      let matrix := (← whnfR (← inferType body.appFn!)).isAppOf ``Matrix
      return ← use rules goal (if matrix then ``Computes.row else ``Computes.entry)
        [(`f, ← mkLambdaFVars xs body.appFn!), (`i, body.appArg!)]
    for h : i in [0:args.size] do
      let a := args[i]
      if mentions x a && !isPart a && !(← inferType a).isAppOf ``Law && !xs.pop.any (mentions · a) then
        return ← share a (.lam `y (← inferType a) (mkAppN head (args.set! i (.bvar 0))) .default)
    let some unfolded ← unfoldDefinition? body | throwError "there is no rule for{indentExpr body}"
    continueWith unfolded

partial def build (rules : Array Expr) (goal : MVarId) : MetaM Unit := goal.withContext do
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  if target.isForall then return ← build rules (← goal.intro1).2
  let f := subject target
  forallBoundedTelescope (← inferType f) (some (if target.isAppOf ``Program then 2 else 1)) fun xs _ =>
    buildBody rules goal xs (f.beta xs)

end

/-- The theorems in the namespace `OneUnknown.Rule` that have been proved so far. -/
def standardRules : MetaM (Array Expr) := do
  let names := #[`add, `sub, `mul, `neg, `inv, `equal, `convert, `cast, `round, `and, `or, `beq, `bne, `select, `isUnit,
    `of, `addVec, `subVec, `negVec, `smulVec, `dotProduct, `mulVec, `vecMul, `addMatrix, `subMatrix, `negMatrix,
    `mulMatrix, `cons, `snoc, `sumElim].map (`OneUnknown.Rule ++ ·)
  (names.filter (← getEnv).contains).mapM mkConstWithFreshMVarLevels

end ProgramTactic

syntax "program" (" [" term,* "]")? : tactic

open Lean Meta Elab Tactic ProgramTactic in
elab_rules : tactic | `(tactic| program $[[$given,*]]?) => withMainContext do
  let given ← (given.map (·.getElems)).getD #[] |>.mapM fun (term : Term) =>
    Term.withoutModifyingElabMetaStateWithInfo do
      let e ← Term.elabTerm term none
      Term.synthesizeSyntheticMVars (postpone := .no) (ignoreStuckTC := true)
      return (← abstractMVars (← instantiateMVars e)).expr
  let goal ← getMainGoal
  let kind := (← instantiateMVars (← goal.getType)).consumeMData.getAppFn.constName!
  let goals ← goal.apply (← mkConstWithFreshMVarLevels (kind ++ `mono))
  let main :: costs ← goals.filterM fun g => do isProp (← g.getType)
    | throwError "the goal is not about a program"
  build (given ++ (← standardRules)) main
  replaceMainGoal costs

macro "cost" : tactic => `(tactic| all_goals
  (try simp only [Fintype.card_fin, Fintype.card_sum, mul_zero, add_zero, zero_add, mul_one, le_refl, zero_le]) <;>
    first | omega | (ring_nf <;> omega))

end OneUnknown
