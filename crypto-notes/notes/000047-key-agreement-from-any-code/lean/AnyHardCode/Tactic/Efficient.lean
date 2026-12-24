import AnyHardCode.Basic.Draw
import AnyHardCode.Tactic.ByParts

/-! # The attribute `@[efficient]`

Nearly every construction in this project is efficient for the evident reason: it is put together from efficient parts.
Marking a definition `foo` with `@[efficient]` states this and proves it. The theorem is called `foo.efficient`. It says
that if all the arguments of `foo` are computed in polynomial time from some parameters, then so is its value.

What "computed" means depends on the type: `PTime` for data, `PDec` for a proposition, `PApprox` for a law, and
`T.Efficient` for a type `T` that defines such a predicate. An argument that is a type is taken to be `Listed` if it is a
`Fintype`, and otherwise `Bounded`. Fields, groups and actions are taken to have efficient operations. Hypotheses that the
proof does not use are dropped.

The command `efficient foo by tactics` does the same with a proof of one's own. In it, the parameters have the code `e`,
each argument `x` has become a family `x` with a hypothesis `hx`, and `foo` is already unfolded. -/

namespace AnyHardCode.Tactic
open Lean Meta Elab Complexity

/-- Whether the functions of type `T` are to be computed as whole tables, and not one value at a time. -/
def isTable (T : Expr) : MetaM Bool := forallTelescope T fun xs _ => xs.allM fun x => do
  let D ← whnfR (← inferType x)
  if (← isProp D) || D.isForall || [``Finset, ``Matrix, ``Equiv].any D.isAppOf then return false
  return (← synthInstance? (← mkAppM ``Fintype #[D])).isSome

/-- The claim that the family `f` is computed from parameters with the code `e`, if there is anything to compute. -/
partial def claim (e f : Expr) : MetaM (Option Expr) := do
  let dom := (← whnf (← inferType e)).bindingDomain!
  withLocalDeclD `a dom fun a => do
    let x := f.beta #[a]
    let raw := (← inferType x).headBeta.cleanupAnnotations
    let T ← whnfR raw
    if ← isProp T then return none
    if T.isProp then return some (← mkAppM ``PDec #[e, f])
    if T.isSort then
      let listed := (← synthInstance? (← mkAppM ``Fintype #[x])).isSome
      return ← observing? <|
        if listed then mkAppOptM ``Listed #[dom, e, f, none, none] else mkAppOptM ``Bounded #[dom, e, f, none]
    for t in [raw, T] do
      if let some c := t.getAppFn.constName? then
        if (← getEnv).contains (c ++ `Efficient) then return some (← mkAppM (c ++ `Efficient) #[e, f])
    if T.isAppOf ``Law then return some (← mkAppM ``PApprox #[e, f])
    let .forallE _ D _ _ := T | observing? (mkAppM ``PTime #[e, f])
    let isCondition ← isProp D
    unless isCondition do
      if ← isTable T then
        if let some table ← observing? (mkAppM ``PTime #[e, f]) then return some table
    let D ← mkLambdaFVars #[a] D
    let some e' ← observing? <| if isCondition then mkAppOptM ``sub #[dom, e, D] else mkAppOptM ``ext #[dom, e, D, none]
      | return none
    let f' ← withLocalDeclD `p (← whnf (← inferType e')).bindingDomain! fun p => do
      let pair := if isCondition then ``Subtype else ``Sigma
      mkLambdaFVars #[p] (f.beta #[.proj pair 0 p, .proj pair 1 p])
    claim e' f'

/-- Turns each argument of a function of type `type` into a family that depends on `a`. -/
partial def withFamilies {β : Type} (a type : Expr) (k : Array Expr → TermElabM β) (xs : Array Expr := #[]) :
    TermElabM β := do
  let .forallE name D body info := type | k xs
  withLocalDecl name (if info.isInstImplicit then info else .implicit) (← mkForallFVars #[a] D.cleanupAnnotations) fun x =>
    withFamilies a (body.instantiate1 (.app x a)) k (xs.push x)

/-- The hypothesis that goes with one argument, and its name. -/
def hypothesis (a e x : Expr) : MetaM (Option (Name × Expr)) := do
  let decl ← x.fvarId!.getDecl
  let named (y : Expr) (pre : String) : MetaM Name := do
    let some id := y.getAppFn.fvarId? | return .mkSimple pre
    return .mkSimple (pre ++ (← id.getUserName).eraseMacroScopes.toString false)
  unless decl.binderInfo.isInstImplicit do return (← claim e x).map (← named x "h", ·)
  let dom ← inferType a
  let family (y : Expr) : MetaM Expr := return (← mkLambdaFVars #[a] y).eta
  observing? do
    match (← inferType (.app x a)).getAppFnArgs with
    | (``Field, #[F]) => return (← named F "field", ← mkAppOptM ``PRing #[dom, e, ← family F, none, none, none])
    | (``Group, #[G]) => return (← named G "group", ← mkAppOptM ``PGroup #[dom, e, ← family G, none, none])
    | (``MulAction, #[G, X, _]) =>
      return (← named X "action", ← mkAppOptM ``PAction #[dom, e, ← family G, ← family X, none, none, none])
    | _ => failure

/-- States and proves `name.efficient`, and makes it a rule of `polytime`. -/
def derive (name : Name) (proof : Syntax) : TermElabM Unit := withCurrHeartbeats do
  let info ← getConstInfo name
  let const := Expr.const name (info.levelParams.map .param)
  withLocalDecl `α .implicit (.sort 1) fun α => do
  withLocalDecl `e .implicit (← mkArrow α (.const ``Complexity.Tree [])) fun e => withLocalDeclD `a α fun a =>
  withFamilies a info.type fun xs => do
    let args := xs.map (.app · a)
    let hyps ← xs.filterMapM (hypothesis a e ·)
    let some goal ← claim e (← mkLambdaFVars #[a] (mkAppN const args)) | throwError "efficient: nothing to compute"
    let unfolded ← Core.betaReduce (goal.replace fun t => if t == const then info.value? else none)
    withErasedFVars #[a.fvarId!] <| withLocalDeclsDND hyps fun hs => do
      let value ← Term.withDeclName (name ++ `efficient) do
        let main ← mkFreshExprSyntheticOpaqueMVar unfolded
        let mut g := main.mvarId!
        for part in ← hs.flatMapM (consequences ·) do g := (← g.note (← mkFreshUserName `h) part).2
        let left ← Elab.Tactic.run g (Elab.Tactic.evalTactic proof)
        for open' in left do
          open'.withContext do logError m!"{name} is efficient only if{indentExpr (← open'.getType)}"
          open'.admit
        Term.synthesizeSyntheticMVarsNoPostponing
        instantiateMVars main
      let used := (collectFVars {} value).fvarSet
      let vars := #[α, e] ++ xs ++ if value.hasSorry then hs else hs.filter (used.contains ·.fvarId!)
      addDecl <| .thmDecl
        { name := name ++ `efficient, levelParams := info.levelParams
          type := ← instantiateMVars (← mkForallFVars vars goal)
          value := ShareCommon.shareCommon' (← instantiateMVars (← mkLambdaFVars vars value)) }
  Term.applyAttributes (name ++ `efficient) #[{ name := `ptime, stx := ← `(attr| ptime) }]

/-- Proves that a definition is efficient, by following its shape. -/
syntax (name := efficient) "efficient" : attr

initialize registerBuiltinAttribute {
  name := `efficient
  descr := "proves that a definition takes polynomial time"
  applicationTime := .afterCompilation
  add := fun name _ _ => do (derive name (← `(tactic| all_goals by_parts))).run'.run' }

/-- Proves that a definition is efficient, by the given tactics. -/
elab "efficient " name:ident " by " proof:tacticSeq : command => Command.liftTermElabM do
  derive (← realizeGlobalConstNoOverloadWithInfo name) proof

end AnyHardCode.Tactic
