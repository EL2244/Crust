import RigidMatrices.Checking.Tactic.Terms

/-!
# The tactic `checkable`: premises that are not judgments

Most of them are inequalities between exponents. Nothing here has to be trusted.
-/

namespace RigidMatrices.Tactic

open Lean Meta

/-- What the hypotheses `∀ γ, …` and the promises of its context say about the input `γ`, and about the inputs that it
extends. -/
partial def factsAbout (γ : Expr) : MetaM (Array Expr) := do
  let Γ ← whnfR (← inferType γ)
  let facts ← (← getLocalHyps).filterMapM fun h => do
    let .forallE _ domain _ _ := (← instantiateMVars (← inferType h)).consumeMData | return none
    return if ← withReducible (isDefEq domain Γ) then some (h.app γ) else none
  if Γ.isAppOf ``Subtype then
    return facts.push (← mkAppM ``Subtype.property #[γ]) ++ (← factsAbout (← mkAppM ``Subtype.val #[γ]))
  if Γ.isAppOf ``Sigma || Γ.isAppOf ``Prod then
    return facts ++ (← factsAbout (← mkAppM (Γ.getAppFn.constName ++ `fst) #[γ]))
  return facts

/-- Proves `∀ γ, …` by `omega`, from the facts about `γ`. -/
def arithmetic? (t : Expr) : MetaM (Option Expr) := observing? <| forallTelescope t fun xs goal => do
  let clean (e : Expr) : MetaM Expr := do
    Meta.transform (← plainOrder (← instantiateMVars e)) (post := fun e => return .done (← simplifyHead e))
      (pre := fun e =>
        return if e.isLambda then .done e else if e.isHeadBetaTarget then .visit e.headBeta else .continue)
  let facts ← xs[0]?.elim (pure #[]) factsAbout
  let cleaned ← facts.mapM fun h => do mkExpectedTypeHint h (← clean (← inferType h))
  let proof ← mkFreshExprMVar (← clean goal)
  if let some g ← proof.mvarId!.falseOrByContra then
    g.withContext do Elab.Tactic.Omega.omega ((← getLocalHyps) ++ cleaned).toList g
  mkLambdaFVars xs (← instantiateMVars proof)

/-- Proves that every tuple consists of the fields of a structure. -/
def surjective? (t : Expr) : MetaM (Option Expr) := observing? <| forallTelescopeReducing t fun xs goal => do
  let_expr Exists type p := goal | failure
  let type' ← whnf type
  let .const c levels := type'.getAppFn | failure
  guard (isStructure (← getEnv) c)
  let ctor := mkAppN (.const (getStructureCtor (← getEnv) c).name levels) type'.getAppArgs
  let x := mkAppN ctor (← forallMetaTelescope (← inferType ctor)).1
  let some (_, a, b) := (p.beta #[x]).eq? | failure
  guard (← isDefEq a b)
  let x ← instantiateMVars x
  guard !x.hasExprMVar
  mkLambdaFVars xs (← mkAppOptM ``Exists.intro #[type, p, x, ← mkEqRefl b])

/-- Solves `∀ x, a x ≤ ?b x.1` when `a` depends only on `x.1`. -/
def uniformBound? (t : Expr) : MetaM (Option Expr) := observing? do
  let .forallE n Γ le _ := t | failure
  guard (le.isAppOfArity ``LE.le 4 && le.appArg!.getAppFn.isMVar)
  let plain ← plainOrder (.lam n Γ le.appFn!.appArg! .default)
  let some a := strip ``Sigma.fst 0 plain.bindingBody! | failure
  guard (← isDefEq le.appArg!.getAppFn (.lam n (Γ.getArg! 0) a .default))
  return .lam n Γ (mkApp (.const ``Nat.le_refl []) le.appFn!.appArg!) .default

/-- Proves a premise that is not a judgment. -/
def sideCondition? (t : Expr) : MetaM (Option Expr) := do
  if t.hasExprMVar then return ← uniformBound? t
  if let some h ← withReducible (findLocalDeclWithType? t) then return mkFVar h
  if t.getForallBody.isAppOf ``Function.Surjective then return ← surjective? t
  if t.getForallBody.eq?.any (·.2.1.isAppOf ``Data.read) then
    return ← forallTelescope t fun xs eq => do
      unless ← isDefEq eq.appFn!.appArg! eq.appArg! do return none
      some <$> mkLambdaFVars xs (← mkEqRefl eq.appArg!)
  arithmetic? t

end RigidMatrices.Tactic
