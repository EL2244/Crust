import OneHardCode.Rules.Affine

/-!
# Two tactics

`affine` proves `AffineIn σ f` by following the formula for `f`. It knows the components of `σ`, if that is a tuple, and the
hypotheses of the form `∀ …, AffineIn σ' g`, where `σ'` may be a part of `σ` on a smaller sample space. `affine [h]` also uses
the lemma `h` to show that a function is additive in one argument.

`cancel_pairs` proves an equation between sums, in a vector space over the field with two elements.
-/

namespace OneHardCode
open Complexity

section
variable {V : Type} [AddCommGroup V] [Module F2 V]

theorem eq_of_sum_eq_zero {x y : V} (h : x + y = 0) : x = y := sub_eq_zero.1 ((ZModModule.sub_eq_add x y).trans h)

theorem nsmul_eq_ite (n : ℕ) (x : V) : n • x = if n % 2 = 0 then 0 else x := by
  rw [nsmul_eq_mod_nsmul n (ZModModule.char_nsmul_eq_zero 2 x)]
  rcases n.mod_two_eq_zero_or_one with h | h <;> simp [h]

theorem zsmul_eq_ite (n : ℤ) (x : V) : n • x = if n % 2 = 0 then 0 else x := by
  rw [← Int.cast_smul_eq_zsmul F2, ← ZMod.intCast_mod]
  rcases n.emod_two_eq_zero_or_one with h | h <;> simp [h]

end

/-- Proves an equation between sums in which each term occurs an even number of times. -/
scoped macro "cancel_pairs" : tactic =>
  `(tactic| (apply eq_of_sum_eq_zero; abel_nf <;>
      simp only [zsmul_eq_ite, nsmul_eq_ite, Int.reduceMod, Int.reduceNeg, Nat.reduceMod, ↓reduceIte, add_zero, zero_add]))

section
open Lean Meta Elab Tactic

/-- Proofs that `f` and its components are affine in `σ`, from a proof `h` for `f`. -/
partial def AffineIn.components (σ f h : Expr) : MetaM (Array Expr) := do
  let h ← mkExpectedTypeHint h (← mkAppM ``AffineIn #[σ, f])
  let parts ← lambdaBoundedTelescope f 1 fun ω body => do
    let body := body.consumeMData.headBeta
    if ω.size = 1 && body.isAppOfArity ``Prod.mk 4 then
      return some (← mkLambdaFVars ω (body.getArg! 2), ← mkLambdaFVars ω (body.getArg! 3))
    else return none
  let some (a, b) := parts | return #[h]
  return #[h] ++ (← components σ a (← mkAppM ``AffineIn.fst #[h])) ++ (← components σ b (← mkAppM ``AffineIn.snd #[h]))

/-- Closes the goal `g`, or fails and records in `stuck` the first formula that no rule fits. -/
partial def AffineIn.prove (additivity : Syntax) (stuck : IO.Ref (Option MessageData)) (depth : Nat) (g : MVarId) :
    TacticM Unit := do
  let (_, g) ← withReducible g.intros
  g.withContext do
  let goal ← whnfR (← instantiateMVars (← g.getType))
  unless goal.isAppOf ``AffineIn do return ← g.assumption
  let σ ← Core.betaReduce goal.appFn!.appArg!
  let f := goal.appArg!
  let Ω := goal.getArg! 0
  let solve (gs : List MVarId) (depth := depth) : TacticM Unit := gs.forM fun g => do
    unless ← g.isAssigned do prove additivity stuck depth g
  let attempt (x : TacticM Unit) : TacticM Bool := try x; pure true catch _ => pure false
  let rule (name : Name) : TacticM Unit := do solve (← g.apply (← mkConstWithFreshMVarLevels name))
  -- The ways to write the formula as a function of its only subterm that depends on the sample.
  let (constant, head, splits, outer) ← withLocalDeclD `ω Ω fun ω => do
    let body := (← zetaReduce (← Core.betaReduce (f.beta #[ω])) (zetaDelta := false)).consumeMData
    let varies (e : Expr) := e.containsFVar ω.fvarId!
    let split (sub : Expr) (context : Expr → Expr) : MetaM (Expr × Expr) := do
      return (← mkLambdaFVars #[ω] sub, ← withLocalDeclD `y (← inferType sub) fun y => mkLambdaFVars #[y] (context y))
    let args := body.getAppArgs
    let mut splits := #[]
    let mut outer := #[]
    if let .proj name i e := body then splits := splits.push (← split e (.proj name i))
    if let [i] := (List.range args.size).filter fun i => varies args[i]! then
      unless varies body.getAppFn do
        let s ← split args[i]! fun y => mkAppN body.getAppFn (args.set! i y)
        splits := splits.push s
        outer := outer.push s
    if body.isApp && !varies body.appArg! then splits := splits.push (← split body.appFn! (mkApp · body.appArg!))
    outer := outer.push (← mkLambdaFVars #[ω] ω, f)
    return (!varies body, (if body.isLambda then `fun else body.getAppFn.constName?.getD .anonymous, args.size), splits, outer)
  if constant then return ← rule ``AffineIn.const
  let mut facts := #[]
  for d in ← getLCtx do
    if !d.isImplementationDetail then
      let c := (← instantiateMVars d.type).consumeMData.getForallBody
      if c.isAppOf ``AffineIn || c.isAppOf ``Affine then facts := facts.push d.toExpr
  for h in (← components σ σ (← mkAppM ``AffineIn.refl #[σ])) ++ facts do
    if ← attempt do solve (← withReducibleAndInstances (g.apply h)) then return
  match head with
  | (`fun, _) => return ← rule ``AffineIn.pi
  | (``HAdd.hAdd, 6) => return ← rule ``AffineIn.add
  | (``HSub.hSub, 6) => return ← rule ``AffineIn.sub
  | (``Prod.mk, 4) => return ← rule ``AffineIn.pair
  | (``Finset.sum, 5) => return ← rule ``AffineIn.sum
  | (``_root_.ite, 5) => return ← rule ``AffineIn.ite
  | (``Sum.elim, 5) => return ← rule ``AffineIn.sumElim
  | (``Matrix.fromRows, 6) => return ← rule ``AffineIn.fromRows
  | (``Matrix.fromCols, 6) => return ← rule ``AffineIn.fromCols
  | _ => pure ()
  let close (proof : Expr) : TacticM Unit := do
    unless ← isDefEq (← inferType proof) goal do failure
    g.assign proof
  if depth < 2 then
    for (inner, φ) in outer do
      for h in facts do
        if ← attempt do
          let (xs, _, c) ← forallMetaTelescope (← inferType h)
          let c ← whnfR c
          unless ← withReducibleAndInstances (isDefEq (← inferType c.appArg!) (← inferType φ) <&&> isDefEq c.appArg! φ) do failure
          let rest ← g.apply (← mkAppM' (← mkAppOptM ``AffineIn.through
            #[Ω, c.getArg! 0, goal.getArg! 1, c.getArg! 1, c.getArg! 2, goal.getArg! 3, c.getArg! 3, c.getArg! 4, σ,
              c.getArg! 5, c.getArg! 6, inner, mkAppN h xs]) #[])
          solve (rest ++ xs.toList.map (·.mvarId!)) (depth + 1)
        then return
  for (inner, φ) in splits do
    if ← attempt do
      let h ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``AffineIn #[σ, inner])
      let step ← mkAppM ``AffineIn.additive #[h, φ]
      let side ← mkFreshExprSyntheticOpaqueMVar (← Core.betaReduce (← whnfR (← inferType step)).bindingDomain!)
      unless (← withoutRecover (evalTacticAt additivity side.mvarId!)).isEmpty do failure
      solve [h.mvarId!]
      close (mkApp step side)
    then return
  if depth = 0 && (← stuck.get).isNone then stuck.set (← addMessageContext m!"{goal}")
  failure

/-- Proves `AffineIn σ f` by following the formula for `f`. -/
scoped syntax "affine" (" [" term,* "]")? : tactic

elab_rules : tactic | `(tactic| affine $[[$lemmas,*]]?) => do
  let extra ← ((lemmas.map (·.getElems)).getD #[]).mapM fun t => `(Parser.Tactic.simpLemma| $t:term)
  let additivity ← `(tactic| (intro _ _; first
    | (simp only [map_add, add_smul, smul_add, add_mul, mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_kronecker,
        Matrix.kronecker_add, Matrix.transpose_add, Matrix.add_mulVec, Matrix.mulVec_add, add_dotProduct, dotProduct_add,
        codeword_add, codeword_add_left, Matrix.add_apply, Pi.add_apply, LinearMap.add_apply, AddMonoidHom.add_apply,
        Prod.fst_add, Prod.snd_add, $extra,*]; done)
    | rfl))
  let stuck ← IO.mkRef none
  let g :: rest ← getUnsolvedGoals | throwNoGoalsToBeSolved
  try AffineIn.prove additivity stuck 0 g
  catch e => throwError "affine: no rule for {(← stuck.get).getD e.toMessageData}"
  setGoals rest

end
end OneHardCode
