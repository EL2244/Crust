import TriangleKeys.Cost.Tables

/-!
# The tactic `locality`

It proves `Local b fun n x => e` and `LocalNat b fun n x => e` by following the shape of `e`. It uses the hypotheses and the
lemmas marked `@[locality]`, unfolds this project's definitions where none of these applies, and leaves as goals whatever it
cannot handle. A fact is either a rule, such as `Local b f → Local b g → Local b fun n x => f n x + g n x`, or it says that one
operation is local, such as `Local 0 fun n (p : A n × B n) => g n p.1 p.2`.
-/

open Lean Meta Elab Tactic

namespace TriangleKeys.Locality

def isClaim (e : Expr) : Bool := e.isAppOfArity ``Local 6 || e.isAppOfArity ``LocalNat 4

/-- Reduce `let`, `match` on tuples and projections of pairs, at the head of a term. -/
partial def tidy (e : Expr) : MetaM Expr := do
  let e ← withReducible (whnfCore e)
  let args := e.getAppArgs
  let project (i : Nat) (p : Expr) (rest : Array Expr) : MetaM Expr := do
    let p ← tidy p
    if p.isAppOfArity ``Prod.mk 4 then tidy ((p.getArg! (2 + i)).beta rest)
    else return mkAppN (← withDefault <| mkAppM (if i = 0 then ``Prod.fst else ``Prod.snd) #[p]) rest
  match e.getAppFn with
  | .proj ``Prod i p => project i p args
  | .const ``Prod.fst _ => if args.size < 3 then pure e else project 0 args[2]! (args.extract 3 args.size)
  | .const ``Prod.snd _ => if args.size < 3 then pure e else project 1 args[2]! (args.extract 3 args.size)
  | _ => pure e

/-- Run `k n x e` on a claim about `fun n x => e`. -/
def withBody {α} (claim : Expr) (k : Expr → Expr → Expr → MetaM α) : MetaM α :=
  withLocalDeclD `n (mkConst ``Nat) fun n => withLocalDeclD `x ((claim.getArg! 0).beta #[n]) fun x => do
    k n x (← tidy (claim.appArg!.beta #[n, x]))

/-- A rule or a hypothesis, with the head symbol of its body and the number of arguments of this symbol. -/
structure Fact where
  proof : Expr
  head : Name
  arity : Nat

def headOf (e : Expr) : Name :=
  match e.getAppFn with
  | .const c _ => c
  | .fvar v => v.name
  | .forallE .. => `forall
  | _ => .anonymous

/-- The facts, latest first. -/
def collectFacts : MetaM (Array Fact) := do
  let rules ← (← labelled `locality).mapM fun c => mkConstWithFreshMVarLevels c
  (rules ++ (← getLocalHyps)).reverse.filterMapM fun proof => do
    forallTelescope (← instantiateMVars (← inferType proof)) fun _ claim => do
      let claim := claim.cleanupAnnotations
      if isClaim claim then withBody claim fun _ _ e => pure (some ⟨proof, headOf e, e.getAppNumArgs⟩) else pure none

/-- Find the instances among the arguments, and return the arguments that are still open. -/
def remaining (goal : MVarId) (args : Array Expr) (infos : Array BinderInfo) : MetaM (List MVarId) := do
  synthAppInstances `locality goal args infos false false
  (args.toList.map (·.mvarId!)).filterM fun m => return !(← m.isAssigned)

/-- Apply a lemma, some of whose arguments are given by name. -/
def applyWith (goal : MVarId) (rule : Name) (given : List (Name × Expr)) : MetaM (List MVarId) := withDefault do
  let rule ← mkConstWithFreshMVarLevels rule
  let type ← inferType rule
  let (args, infos, claim) ← forallMetaTelescope type
  for (name, value) in (`X, (← goal.getType).getArg! 0) :: given do
    guard (← isDefEq args[type.getForallBinderNames.idxOf name]! value)
  -- In a lookup, the table determines all the types. Unification could not find how the other entries of a tuple are written.
  if given.any (·.1 == `i) then synthAppInstances `locality goal args infos false false
  guard (← isDefEq claim (← goal.getType))
  goal.assign (mkAppN rule args)
  remaining goal args infos

/-- A tuple of unknowns. -/
partial def unknowns (type : Expr) : MetaM Expr := do
  let type ← whnfCore type
  if type.isAppOfArity ``Prod 2 then mkAppM ``Prod.mk #[← unknowns (type.getArg! 0), ← unknowns (type.getArg! 1)]
  else mkFreshExprMVar type

/-- Use a fact that one operation is local, by finding its argument in the goal. `how` is `comp` or `call`. -/
def applyOperation (goal : MVarId) (proof : Expr) (how : Name) : MetaM (List MVarId) := do
  let (args, infos, claim) ← forallMetaTelescope (← instantiateMVars (← inferType proof))
  let claim := claim.cleanupAnnotations
  let target ← goal.getType
  guard (claim.getAppFn == target.getAppFn && !(claim.getArg! 0).eta.isMVar)
  let argument ← withBody target fun n x e => do
    let p ← unknowns ((claim.getArg! 0).beta #[n])
    let pattern ← Meta.transform (claim.appArg!.beta #[n, p]) (post := fun e => do
      if e.isAppOf ``Prod.fst || e.isAppOf ``Prod.snd then return .done (← tidy e) else return .done e)
    guard (← isDefEq (← tidy pattern) e)
    let p ← instantiateMVars p
    guard !p.hasExprMVar
    mkLambdaFVars #[n, x] p
  let rest ← remaining goal args infos
  let goals ← applyWith goal (target.getAppFn.constName! ++ how) [(`hg, mkAppN proof args), (`f, argument)]
  (goals ++ rest).filterM fun m => return !(← m.isAssigned)

/-- The ways to take one step, in the order in which they are tried. -/
def steps (facts : Array Fact) (goal : MVarId) : MetaM (Array (MetaM (List MVarId))) := do
  let claim ← goal.getType
  withBody claim fun n x e => do
    let use (rule : Expr) := goal.apply rule { synthAssignedInstances := false }
    let restate (e : Expr) : MetaM (MetaM (List MVarId)) := do
      let claim := mkApp claim.appFn! (← mkLambdaFVars #[n, x] e)
      return do return [← goal.replaceTargetDefEq claim]
    let isFixed (e : Expr) := !e.containsFVar n.fvarId! && !e.containsFVar x.fvarId!
    if e == x then return #[applyWith goal ``Local.id []]
    if e.isLambda && !e.eta.isLambda then return #[← restate e.eta]
    let mut steps := #[]
    if claim.isAppOf ``LocalNat && !e.containsFVar x.fvarId! then
      steps := steps.push (applyWith goal ``LocalNat.param [(`N, ← mkLambdaFVars #[n] e)])
    else if isFixed e then steps := steps.push (applyWith goal ``Local.const [(`y, e)])
    let same := facts.filter (·.head == headOf e)
    for fact in same do
      if fact.arity == e.getAppNumArgs then
        steps := steps ++ #[use fact.proof, applyOperation goal fact.proof `comp, applyOperation goal fact.proof `call]
    if e.isLambda then
      if isFixed e.bindingDomain! then steps := steps.push (applyWith goal ``Local.tuple [(`t, claim.appArg!)])
      steps := steps.push (applyWith goal ``Local.table [(`t, claim.appArg!)])
    else if same.any (e.getAppNumArgs < ·.arity) then steps := steps.push (applyWith goal ``Local.table [(`t, claim.appArg!)])
    if let .app t i := e then
      let arity := (← inferType e.getAppFn).getForallBinderNames.length
      if e.getAppFn.isFVar || arity < e.getAppNumArgs || same.any (·.arity < e.getAppNumArgs) then
        let table := (`t, ← mkLambdaFVars #[n, x] t)
        let rule := if (← whnfR (← inferType t)).isAppOf ``Matrix then ``Local.row else ``Local.app
        if isFixed i then steps := steps.push (applyWith goal ``Local.entry [table, (`i, i)])
        steps := steps.push (applyWith goal rule [table, (`i, ← mkLambdaFVars #[n, x] i)])
    if (`TriangleKeys).isPrefixOf (privateToUserName (headOf e)) || [``id, ``Function.comp, ``Ne].contains (headOf e) then
      if let some e ← withDefault (unfoldDefinition? e) then steps := steps.push (← restate e)
    return steps

partial def solve (facts : Array Fact) (goal : MVarId) : MetaM (List MVarId) := withIncRecDepth do
  unless isClaim (← instantiateMVars (← goal.getType)).cleanupAnnotations.getForallBody do return [goal]
  let (_, goal) ← goal.intros
  goal.withContext do
    let claim ← Core.betaReduce (← instantiateMVars (← goal.getType)).cleanupAnnotations
    let goal ← goal.replaceTargetDefEq (← withBody claim fun n x e => return mkApp claim.appFn! (← mkLambdaFVars #[n, x] e))
    goal.setType (← instantiateMVars (← goal.getType)).cleanupAnnotations
    for step in ← steps facts goal do
      if let some goals ← observing? (withReducibleAndInstances step) then return ← goals.flatMapM (solve facts)
    return [goal]

/-- Follow the formula, and leave the inequalities between exponents. -/
elab "follow_formula" : tactic => withOptions (synthInstance.maxSize.set · 4096) do
  liftMetaTactic fun goal => do solve (← collectFacts) goal

/-- Prove that a map is local. -/
macro "locality" : tactic => `(tactic| follow_formula <;> try (show (_ : ℝ) ≤ _; exponents))

end TriangleKeys.Locality
