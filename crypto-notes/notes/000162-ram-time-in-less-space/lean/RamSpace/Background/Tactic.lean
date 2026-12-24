import RamSpace.Background.Calculus

/-!
# The tactic `space`

It proves goals such as `Γ.Computes fun a => f a + g a` by following the shape of the expression. It uses the hypotheses,
the terms in `space [h₁, h₂]` and the theorems tagged `@[space_rule]`, and leaves the goals for which it has no rule.

A goal is any `J Γ f …` in which `Γ` is a context and `f` is the next explicit argument. The rules for constants and for unused
variables are looked up under the names `J.const` and `J.weaken`, and the rule for an entry of a table as `J.entry`.
-/

namespace RamSpace.Tactic

open Lean Meta Elab Tactic

/-- The family that a goal is about, in the form `fun a => …`. -/
def subject? (t : Expr) : MetaM (Option Expr) := do
  let args := t.getAppArgs
  unless t.getAppFn.isConst && args.size > 2 do return none
  unless (← inferType args[1]!).isAppOf ``RamSpace.Context do return none
  let info ← getFunInfoNArgs t.getAppFn args.size
  let some (f, _) := ((args.zip info.paramInfo).filter (·.2.isExplicit))[1]? | return none
  forallBoundedTelescope (← inferType f) (some 1) fun xs _ => some <$> mkLambdaFVars xs (f.beta xs)

/-- The predicate of a goal and the symbol at the head of its family. -/
def key? (t : Expr) : MetaM (Option (Name × Name)) := do
  let some f ← subject? t | return none
  lambdaBoundedTelescope f 1 fun _ b => do
    return some (t.getAppFn.constName!, match (← whnfR b).getAppFn with
      | .const c _ => c
      | .fvar x => x.name
      | .forallE .. => `_forall
      | .lam .. => `_fun
      | .proj s i _ => s.mkNum i
      | _ => .anonymous)

/-- Rules, each with the key of its conclusion. -/
abbrev Rules := Array ((Name × Name) × MetaM Expr)

def Rules.add (rules : Rules) (proof : MetaM Expr) : MetaM Rules := withNewMCtxDepth do
  forallTelescope (← instantiateMVars (← inferType (← proof))) fun _ t => do
    return (← key? t.cleanupAnnotations).elim rules fun k => rules.push (k, proof)

def tryRule (g : MVarId) (proof : MetaM Expr) : MetaM (Option (List MVarId)) :=
  observing? <| withReducibleAndInstances do
    g.apply (← proof) { newGoals := .nonDependentOnly, synthAssignedInstances := false }

/-- Drops the last variable of the context if the goal does not mention it. -/
def weaken? (g : MVarId) (t : Expr) : MetaM (Option (List MVarId)) := observing? do
  let args := t.getAppArgs
  let Γ := args[1]!
  guard (Γ.isAppOf ``RamSpace.Context.ext)
  let rest ← args[2:].toArray.mapM fun f => do
    let .forallE _ d _ _ ← whnfR (← inferType f) | return f
    unless ← withReducible (isDefEq d args[0]!) do return f
    withLocalDeclD `p d fun p => do
      let first ← mkAppM ``Sigma.fst #[p]
      let b := (← Core.betaReduce (f.beta #[p])).replace fun e => if e == .proj ``Sigma 0 p then first else none
      let b ← kabstract b first
      guard (!b.containsFVar p.fvarId!)
      return .lam `a (Γ.getArg! 0) b .default
  let h ← mkFreshExprSyntheticOpaqueMVar (mkAppN t.getAppFn (#[Γ.getArg! 0, Γ.getArg! 1] ++ rest))
  let rule ← mkConstWithFreshMVarLevels (t.getAppFn.constName! ++ `weaken)
  let (ms, _, conclusion) ← forallMetaTelescope (← inferType rule)
  guard (← isDefEq (← inferType ms.back!) (← inferType h) <&&> isDefEq ms.back! h <&&> isDefEq conclusion t)
  g.assign (mkAppN rule ms)
  return [h.mvarId!]

/-- Reads `fun a => f a (i a)` as an entry of the table `f`. -/
def entry? (g : MVarId) (t : Expr) : MetaM (Option (List MVarId)) := do
  let some (.lam a d (.app f i) bi) ← subject? t | return none
  tryRule g do
    let rule ← mkConstWithFreshMVarLevels (t.getAppFn.constName! ++ `entry)
    let (ms, infos, _) ← forallMetaTelescope (← inferType rule)
    let some k := infos.findIdx? (·.isExplicit) | failure
    for (m, e) in [(ms[k]!, Expr.lam a d f bi), (ms[k + 1]!, .lam a d i bi)] do
      guard (← isDefEq (← inferType m) (← inferType e) <&&> isDefEq m e)
    for m in ms[:k], info in infos do
      if info.isInstImplicit then m.mvarId!.assign (← synthInstance (← inferType m))
    return mkAppN rule ms[:k + 2]

partial def solve (rules : Rules) (g : MVarId) : MetaM (List MVarId) := g.withContext do
  if ← g.isAssigned then return []
  let t := (← zetaReduce (← Core.betaReduce (← instantiateMVars (← g.getType)))).cleanupAnnotations
  let g ← g.replaceTargetDefEq t
  if ← withReducibleAndInstances g.assumptionCore then return []
  let some k ← key? t | return [g]
  let some f ← subject? t | return [g]
  let named (n : Name) := tryRule g (mkConstWithFreshMVarLevels n)
  let steps := (if f.bindingBody!.hasLooseBVars then [] else [named (k.1 ++ `const)]) ++
    [weaken? g t, named ``RamSpace.Context.Computes.var, named ``RamSpace.Context.Computes.known] ++
    (rules.toList.filter (·.1 == k)).map (tryRule g ·.2) ++ [entry? g t]
  for step in steps do
    if let some gs ← step then return (← gs.mapM (withIncRecDepth <| solve rules ·)).flatten
  return [g]

syntax (name := space) "space" (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| space $[[$terms,*]]?) => do
    for t in (terms.map (·.getElems)).getD #[] do evalTactic (← `(tactic| have := $t))
    liftMetaTactic fun g => do
      let mut rules : Rules := #[]
      for h in ← getLocalHyps do
        if (← instantiateMVars (← inferType h)).isForall then rules ← rules.add (pure h)
      for n in ← labelled `space_rule do rules ← rules.add (mkConstWithFreshMVarLevels n)
      solve rules g

end RamSpace.Tactic
