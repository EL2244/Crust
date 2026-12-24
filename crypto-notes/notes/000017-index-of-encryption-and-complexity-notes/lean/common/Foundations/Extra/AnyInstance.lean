import Mathlib
import Lean.Meta.UnificationHint

/-! Proofs that do not distinguish between instances of `Decidable p`, or of `Fintype α`.

A lemma that is stated with classical instances does not literally apply to a type such as `Fin n`, which has
instances of its own, although any two are equal. The term `any_instance% t` elaborates `t` as if they were the
same, and then inserts the equations between them that make the result well typed.

After `open scoped AnyInstance`, the body of a declaration that fails to elaborate is tried again in this way. -/

namespace AnyInstance

open Lean Meta Elab

/-- Runs `x` with the usual notion of definitional equality. -/
def strictly {m : Type → Type} [Monad m] [MonadControlT MetaM m] {α : Type} (x : m α) : m α :=
  withConfig ({ · with unificationHints := false }) x

namespace Inside

/-- The hint by which the elaborator identifies two decisions of a proposition. -/
def decidableHint (p : Prop) (a b : Decidable p) : Prop := a = b

/-- The hint by which the elaborator identifies two enumerations of a type. -/
def fintypeHint (α : Type*) (a b : Fintype α) : Prop := a = b

run_meta
  for val in [``decidableHint, ``fintypeHint] do unificationHintExtension.add { keys := #[.star], val } .scoped

open Tactic in
/-- `omega` sends its proof to the kernel at once. A proof that needs the hints is kept back. -/
@[scoped tactic Lean.Parser.Tactic.omega] def omega : Tactic := fun stx =>
  strictly (Omega.evalOmega stx) <|> liftMetaFinishingTactic fun g => do
    let some g ← g.falseOrByContra | return
    g.withContext do Omega.omega (← getLocalHyps).toList g

end Inside

/-- Whether `a` and `b` are seen to be definitionally equal with little effort. -/
def agree (a b : Expr) : MetaM Bool :=
  withTheReader Core.Context ({ · with maxHeartbeats := 3000000 }) <| withCurrHeartbeats <|
    tryCatchRuntimeEx (withNewMCtxDepth (isDefEq a b)) fun _ => pure false

/-- One step of unfolding, on the side whose head was defined later. -/
def unfoldOne (a b : Expr) : MetaM (Expr × Expr) := do
  let (a', b') := (← whnfCore a, ← whnfCore b)
  if a' != a || b' != b then return (a', b')
  match ← unfoldDefinition? a, ← unfoldDefinition? b with
  | some a', some b' =>
    let hints (e : Expr) : MetaM ReducibilityHints := return (← getConstInfo e.getAppFn.constName!).hints
    if (← hints a).lt (← hints b) then return (a', b)
    return (if (← hints b).lt (← hints a) then a else a', b')
  | some a', none => return (a', b)
  | none, some b' => return (a, b')
  | none, none => failure

/-- A proof of `a ≍ b`, for terms that differ only in instances. -/
partial def equate (a b : Expr) : MetaM Expr := withIncRecDepth do
  if ← strictly (withReducibleAndInstances (agree a b)) then return ← mkHEqRefl a
  let prove (a b : Expr) : MetaM Expr := do mkExpectedTypeHint (← equate a b) (← mkHEq a b)
  let proveEq (a b : Expr) : MetaM Expr := do
    let α ← inferType a
    return mkApp4 (.const ``eq_of_heq [← getLevel α]) α a b (← equate a b)
  let (α, β) := (← inferType a, ← inferType b)
  if ← isProp α then return mkApp4 (.const ``proof_irrel_heq []) α β a b
  if (← isClass? α).any [``Decidable, ``Fintype].contains then
    return ← mkAppOptM ``Subsingleton.helim #[α, β, none, ← proveEq α β, a, b]
  if let (.forallE n d p _, .forallE _ d' q _) := (a, b) then
    if a.isArrow && b.isArrow then return ← mkHEqOfEq (← mkImpCongr (← proveEq d d') (← proveEq p q))
    if ← isProp d then
      let h ← proveEq d d'
      return ← withLocalDeclD n d' fun y => do
        let body ← proveEq (p.instantiate1 (← mkEqMPR h y)) (q.instantiate1 y)
        mkHEqOfEq (mkApp6 (.const ``forall_prop_domain_congr []) d d' (.lam n d p .default) (.lam n d' q .default) h
          (← mkLambdaFVars #[y] body))
    return ← withLocalDeclD n d fun x => do
      mkHEqOfEq (← mkAppM ``pi_congr #[← mkLambdaFVars #[x] (← proveEq (p.instantiate1 x) (q.instantiate1 x))])
  if a.isLambda || b.isLambda then
    let (.forallE n d p _, .forallE _ d' q _) := (← whnf α, ← whnf β) | failure
    return ← withLocalDeclD n d fun x => do
      let hfunext (h : Expr) : MetaM Expr := do
        mkAppOptM ``Function.hfunext #[d, d', Expr.lam n d p .default, Expr.lam n d' q .default, a, b, ← proveEq d d', h]
      if ← isProp d then withLocalDeclD n d' fun y => do withLocalDeclD n (← mkHEq x y) fun h => do
        hfunext (← mkLambdaFVars #[x, y, h] (← prove (a.beta #[x]) (b.beta #[y])))
      else mkHEqOfEq (← mkFunExt (← mkLambdaFVars #[x] (← proveEq (a.beta #[x]) (b.beta #[x]))))
  let n := min a.getAppNumArgs b.getAppNumArgs
  let pairs := ((a.getBoundedAppArgs n).zip (b.getBoundedAppArgs n)).toList.dropWhile fun (x, y) => x == y
  if ← pure (n != 0) <&&> strictly (withReducible (agree (a.stripArgsN n) (b.stripArgsN n))) <&&>
      pairs.allM fun (x, y) => agree x y then
    let rule ← mkHCongrWithArity (a.stripArgsN pairs.length) pairs.length
    return ← (pairs.zip rule.argKinds.toList).foldlM (init := rule.proof) fun h ((x, y), kind) =>
      return mkApp3 h x y (← if kind matches .eq then proveEq x y else equate x y)
  if ← strictly (agree a b) then return ← mkHEqRefl a
  if let (.proj s i x, .proj _ j y) := (a, b) then
    if ← pure (i == j) <&&> agree x y then
      return ← mkAppM ``congr_arg_heq #[.lam `x (← inferType x) (.proj s i (.bvar 0)) .default, ← proveEq x y]
  let (a, b) ← unfoldOne a b
  equate a b

/-- Turns `h` into a proof of `p`, which is its statement up to instances. -/
def coerce (h p : Expr) : MetaM Expr := do
  unless ← isProp p do return h
  let q ← inferType h
  if ← pure (p == q) <||> strictly (withReducibleAndInstances (agree q p)) then return h
  tryCatchRuntimeEx (do
      let e ← equate q p
      if (e.find? (·.isConstOf ``Subsingleton.helim)).isNone then return h
      return mkApp4 (.const ``Eq.mp [0]) q p (mkApp4 (.const ``eq_of_heq [1]) (.sort 0) q p e) h)
    fun _ => pure h

/-- Coerces every proof within `e` to the statement that its place asks for. -/
def repair (e : Expr) : MetaM Expr :=
  Meta.transform e (skipConstInApp := true)
    (pre := fun e => return if ← isTypeFormer e then .done e else .continue)
    (post := fun e => do
      if let .letE n t v b nondep := e then return .done (.letE n t (← coerce v t) b nondep)
      unless e.isApp do return .done e
      let mut f := e.getAppFn
      let mut type ← inferType f
      for a in e.getAppArgs do
        let .forallE _ d b _ ← whnfD type | return .done e
        let a ← coerce a d
        f := .app f a
        type := b.instantiate1 a
      return .done f)

open Term

/-- Elaborates a term without distinguishing between instances of `Decidable p`, or of `Fintype α`. -/
syntax (name := anyInstance) "any_instance% " term : term

@[term_elab anyInstance] def elabAnyInstance : TermElab := fun stx type? => do
  try
    pushScope; activateScoped `AnyInstance.Inside; resetCache
    let e ← instantiateMVars (← withSynthesize (elabTermEnsuringType stx[1] type?))
    withCurrHeartbeats do
      let e ← repair e
      if let some type := type? then coerce e (← instantiateMVars type) else pure e
  finally popScope; resetCache

/-- Elaborates a term as usual, and if that fails with `any_instance%`. -/
syntax (name := ifNeeded) "any_instance_if_needed% " term : term

@[term_elab ifNeeded] def elabIfNeeded : TermElab := fun stx type? => do
  -- `no_implicit_lambda%` marks the expected type, and is meant for this wrapper only.
  let type? := type?.map Expr.consumeMData
  let saved ← Term.saveState
  let errors : CoreM Nat := return (← Core.getMessageLog).toList.countP (·.severity == .error)
  let before ← errors
  let heartbeats ← IO.getNumHeartbeats
  let e? ← tryCatchRuntimeEx (some <$> withoutErrToSorry (withSynthesize (elabTermEnsuringType stx[1] type?)))
    fun _ => pure none
  if let some e := e? then if (← errors) == before then return e
  saved.restore true
  IO.setNumHeartbeats heartbeats
  elabAnyInstance stx type?

/-- Applies `any_instance_if_needed%` to the body of a declaration: to the term, to the right side of each equation, or
to the tactic proofs among the fields. -/
partial def wrap (stx : Syntax) (fields := false) : Syntax :=
  let marked (t : Syntax) := (t.find? (·.isOfKind ``ifNeeded)).isSome
  let mark (t : Syntax) : Syntax :=
    if marked t then t else Unhygienic.run <| withRef t `(no_implicit_lambda% $(⟨mkNode ``ifNeeded #[mkAtom "", t]⟩))
  let below (fields : Bool) := stx.modifyArgs (·.map (wrap · fields))
  if stx.isOfKind ``ifNeeded || stx.isOfKind ``Parser.Termination.suffix then stx
  else if fields then
    if !stx.isOfKind ``Parser.Term.byTactic then below true
    else if marked stx then stx
    -- The proof stays a tactic block, so that it runs after the other fields are known.
    else Unhygienic.run <| withRef stx `(by exact $(⟨mark stx⟩))
  else if stx.isOfKind ``Parser.Command.declValSimple then
    if stx[1].getId.eraseMacroScopes == `rfl then stx else stx.modifyArg 1 mark
  else if stx.isOfKind ``Parser.Term.matchAlt then stx.modifyArg 3 mark
  else below (stx.isOfKind ``Parser.Command.whereStructInst)

@[scoped macro Lean.Parser.Command.declaration] def expandDeclaration : Macro := fun stx => do
  let isBody (s : Syntax) :=
    [``Parser.Command.declValSimple, ``Parser.Command.declValEqns, ``Parser.Command.whereStructInst].any s.isOfKind
  let some i := stx[1].getArgs.findIdx? isBody | Macro.throwUnsupported
  let body := wrap stx[1][i]
  if body.structEq stx[1][i] then Macro.throwUnsupported
  return stx.modifyArg 1 (·.setArg i body)

end AnyInstance
