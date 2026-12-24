import RigidMatrices.Checking.Tactic.State

/-!
# The tactic `checkable`: one rule

A rule about another context is pulled back along a map, and one with a smaller cost or slack is weakened. For this the
tactic refers by name to lemmas that are proved later: `comp`, `mono` and `of_polylog`, for each judgment. Nothing here
has to be trusted.

Throughout, `t` is the goal, `shape` is its shape, and `prove` is the search, which is called for the premises.
-/

namespace RigidMatrices.Tactic

open Lean Meta

variable (prove : Expr → SearchM Expr) (shape : Shape) (t : Expr)

/-- Pulls a judgment back along `g`, to the context of the goal. `reads` shows that a verifier can compute `g`. -/
def pullBack (proof g : Expr) (reads : SearchM Expr) : SearchM Expr := do
  let order ← withLocalDeclD `x (t.getArg! 0) fun x => do mkLambdaFVars #[x] (← mkEqRefl (orderOf t x))
  if shape.size then mkAppM (shape.name ++ `comp) #[proof, g, order]
  else mkAppM (shape.name ++ `comp) #[proof, g, ← reads, order]

/-- The map of contexts that turns the subject of `found` into that of the goal. -/
def substitution (found : Expr) : MetaM Expr := withLocalDeclD `x (t.getArg! 0) fun x => do
  let solve (deep : Bool) : MetaM Expr := do
    let γ ← unknownInput deep (found.getArg! 0)
    let pattern ← Meta.transform ((found.getArg! shape.subject).beta #[γ])
      (pre := fun e => return if e.hasExprMVar then .continue else .done e)
      (post := fun e => return .done (← simplifyHead e))
    guard (← withReducibleAndInstances (isDefEq pattern ((t.getArg! shape.subject).beta #[x])))
    guard (← isDefEq (orderOf found γ) (orderOf t x))
    let γ ← instantiateMVars γ
    guard !γ.hasExprMVar
    mkLambdaFVars #[x] γ
  solve false <|> solve true

/-- Gives `proof` the slack of the goal. -/
def widen (proof : Expr) : MetaM Expr := do
  let found ← instantiateMVars (← inferType proof)
  if ← isDefEq (shape.slackOf found) (shape.slackOf t) then return proof
  let rule ← mkConstWithFreshMVarLevels (shape.name ++ `of_polylog)
  let (ms, _, wide) ← forallMetaTelescope (← inferType rule)
  guard (← isDefEq (← inferType ms.back!) found <&&> isDefEq (shape.slackOf wide) (shape.slackOf t))
  return mkAppN rule (ms.pop.push proof)

/-- Gives `proof` the slack and the cost of the goal. -/
def fitCost (proof : Expr) (strict : Bool) : SearchM Expr := do
  let (Γ, slack) := (t.getArg! 0, shape.slackOf t)
  let found ← instantiateMVars (← inferType proof)
  let sameSlack ← isDefEq (shape.slackOf found) slack
  if let some i := shape.cost then
    -- A rule with a budget of its own is given a polynomial one, or none.
    let cost ← instantiateMVars (found.getArg! i)
    if cost.hasExprMVar && (!sameSlack || !(← withReducibleAndInstances (isDefEq cost (t.getArg! i)))) then
      guard (← withLocalDeclD `x Γ fun x => do
        let polynomial := mkNatAdd (mkNatMul (mkNatLit 100) (orderOf t x)) (mkNatLit 100)
        let e := if slack.isConstOf ``Slack.poly then polynomial else mkNatLit 0
        isDefEq (cost.beta #[x]) (← mkAppM ``HPow.hPow #[mkNatLit 2, e]))
  let proof ← widen shape t proof
  let some i := shape.cost | return proof
  let cost ← instantiateMVars (found.getArg! i)
  if ← withReducible (isDefEq cost (t.getArg! i)) then return proof
  let fits := mkApp5 (.const ``AtMost []) Γ (t.getArg! 1) slack (t.getArg! i) cost
  let h ← if strict then completely (prove fits) else prove fits
  mkAppM (shape.name ++ `mono) #[← instantiateMVars proof, ← mkExpectedTypeHint h fits]

/-- Applies a rule whose first explicit arguments are `given`. With `adapt`, it may be about another context, or a
smaller cost. With `strict`, it fails if a guard among its premises does. -/
def useRule (rule : MetaM Expr) (given : Array Expr := #[]) (adapt := false) (strict := true) :
    SearchM (Option Expr) := attempt do
  let e ← rule
  trace[Meta.debug] "{(← read).depth} by {e}"
  let (ms, kinds, found) ← forallMetaTelescope (← statement e)
  let found ← whnfR found
  let Γ := t.getArg! 0
  let mut proof ← mkExpectedTypeHint (mkAppN e ms) found
  let unify : MetaM Unit := do
    guard (← isDefEq (found.getArg! 0) Γ <&&> isDefEq (found.getArg! 1) (t.getArg! 1))
    for (m, _) in (ms.zip kinds).filter (·.2.isExplicit), v in given do
      guard (← isDefEq (← inferType m) (← inferType v) <&&> isDefEq m v)
    guard (← withTransparency (if given.isEmpty then .instances else .default) <|
      unifySubjects Γ (← instantiateMVars (found.getArg! shape.subject)) (t.getArg! shape.subject))
    synthesize ms kinds
    for i in [2:t.getAppNumArgs] do
      unless adapt && (shape.slack == some i || shape.cost == some i) do
        guard (← withTransparency (if shape.cost == some i then .instances else .default) <|
          isDefEq (found.getArg! i) (t.getArg! i))
  if (← (observing? unify : MetaM _)).isNone then
    guard (adapt && !(← instantiateMVars (found.getArg! 0)).hasExprMVar)
    let g ← substitution shape t found
    proof ← pullBack shape t (← instantiateMVars (← widen shape t proof)) g do
      prove (← mkAppOptM ``Reads #[Γ, t.getArg! 1, shape.slackOf t, constantly Γ 0, none, none, g])
  synthesize ms kinds
  if adapt then proof ← fitCost prove shape t proof strict
  for m in ms do
    let premise ← instantiateMVars (← inferType m)
    if !(← m.mvarId!.isAssigned) && (← isProp premise) then
      let isGuard := shape.isGuard || (shape? (← whnfR premise.cleanupAnnotations)).any (·.isGuard)
      m.mvarId!.assign (← if strict && isGuard then completely (prove premise) else prove premise)
  if let some i := shape.output then
    guard (← isDefEq ((← instantiateMVars (← inferType proof)).getArg! i) (t.getArg! i))
  return proof

/-- Applies the rule with the name `c` in the namespace of the judgment. -/
def useNamed (c : Name) (given : Array Expr := #[]) (strict := true) : SearchM (Option Expr) :=
  useRule prove shape t (mkConstWithFreshMVarLevels (shape.name ++ c)) given false strict

/-- Drops the last variable of the context, if the goal does not use it. With `free`, the cost is dropped too. -/
def weaken (free : Bool) : SearchM (Option Expr) := do
  let some (Γ, inst, first) := smaller? (t.getArg! 1) | return none
  let mut args := #[Γ, inst]
  for i in [2:t.getAppNumArgs] do
    let a := t.getArg! i
    if shape.slack == some i then args := args.push a
    else if shape.output == some i then args := args.push (← mkFreshExprMVar (← mkArrow Γ (.const ``Nat [])))
    else if shape.cost == some i && free then args := args.push (constantly Γ 0)
    else
      let .lam n _ b _ := a | return none
      let some b := strip first.getAppFn.constName 0 b | return none
      args := args.push (.lam n Γ b .default)
  let small := mkAppN t.getAppFn args
  let h ← prove small
  let mut proof ← pullBack shape t (← mkExpectedTypeHint h (← instantiateMVars small)) first do
    let rule := if first.isAppOf ``Sigma.fst then `sigma_fst else if first.isAppOf ``Prod.fst then `fst else `val
    let whole ← mkAppOptM `RigidMatrices.Reads.id
      #[t.getArg! 0, t.getArg! 1, shape.slackOf t, constantly (t.getArg! 0) 0]
    mkAppM (``Reads ++ rule) #[whole]
  if free then proof ← mkAppM `RigidMatrices.Reads.free #[proof, t.getArg! 3]
  if let some i := shape.output then discard <| isDefEq ((← inferType proof).getArg! i) (t.getArg! i)
  return proof

end RigidMatrices.Tactic
