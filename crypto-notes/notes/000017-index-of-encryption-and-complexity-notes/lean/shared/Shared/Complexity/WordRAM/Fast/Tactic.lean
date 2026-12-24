import Shared.Complexity.WordRAM.Fast.Rules

/-! # The tactic `fast`

It proves goals `Fast T f`, `FastDec T p` and `Samples T μ` by following the shape of the function, with the hypotheses and the
rules marked `@[fast_rule]`. A loop over `n` items gives each the time `T / n`. What is left are the inequalities between
times, and the parts for which there is no rule. -/

namespace Complexity.WordRAM

theorem le_share {T m n : ℕ} (i : Fin n) (h : n * m ≤ T) : m ≤ T / n := (Nat.le_div_iff_mul_le i.pos).2 (mul_comm n m ▸ h)
theorem le_share_list {β : Type} {T m : ℕ} {b : β} {l : List β} (mem : b ∈ l) (h : l.length * m ≤ T) : m ≤ T / l.length :=
  le_share ⟨0, List.length_pos_of_mem mem⟩ h

section
variable {α α' : Type} [Stored α] [Stored α'] {β : α → Type} [∀ a, Stored (β a)] {T : α → ℕ} {T' : α' → ℕ}

/-- Calling an algorithm on the argument `φ a`. -/
theorem Fast.call {f : ∀ a, β a} (h : Fast T f) (φ : α' → α) (hφ : Fast T' φ) (le : ∀ a, T (φ a) ≤ T' a) :
    Fast T' fun a => f (φ a) := h.comp hφ le
theorem Samples.call {μ : ∀ a, Law (β a)} (h : Samples T μ) (φ : α' → α) (hφ : Fast T' φ) (le : ∀ a, T (φ a) ≤ T' a) :
    Samples T' fun a => μ (φ a) := h.comp hφ le
end

section

namespace Tactic

open Lean Meta Elab Tactic

/-- The predicate of a goal and the function that it is about. -/
def parse (t : Lean.Expr) : MetaM (Option (Lean.Name × Lean.Expr)) := do
  let t := (← instantiateMVars t).cleanupAnnotations.headBeta
  let .const p _ := t.getAppFn | return none
  unless [``Fast, ``FastDec, ``Samples].contains p do return none
  return some (p, ← withLocalDeclD `a (t.getArg! 0) fun x => do mkLambdaFVars #[x] (← Core.betaReduce (t.appArg!.beta #[x])))

/-- The symbol at the head of the body of a function. -/
def key (f : Lean.Expr) : Lean.Name :=
  match f.bindingBody!.consumeMData.getAppFn with
  | .const c _ => c
  | .forallE .. => `_forall
  | .lam .. => `_lam
  | _ => .anonymous

/-- Applies a rule. The two functions are matched first, since they determine the types. -/
def attempt (g : MVarId) (f : Lean.Expr) (name : Lean.Name) : MetaM (Option (List MVarId)) :=
  observing? do
    let rule ← mkConstWithFreshMVarLevels name
    let (xs, kinds, conclusion) ← forallMetaTelescope (← inferType rule)
    let target := (← instantiateMVars (← g.getType)).cleanupAnnotations.headBeta
    withReducibleAndInstances do
      for i in [0, 1] do guard (← isDefEq (conclusion.getArg! i) (target.getArg! i))
      withLocalDeclD `a f.bindingDomain! fun x => do
        let pattern := conclusion.appArg!.beta #[x]
        let body := (f.beta #[x]).consumeMData
        if pattern.getAppFn.isConst then
          guard (pattern.getAppFn.constName == body.getAppFn.constName && pattern.getAppNumArgs == body.getAppNumArgs)
          for u in pattern.getAppArgs, v in body.getAppArgs do guard (← isDefEq u v)
        else guard (← isDefEq pattern body)
    for x in xs, kind in kinds do
      if kind.isInstImplicit && !(← x.mvarId!.isAssigned) then
        x.mvarId!.assign (← synthInstance (← Core.betaReduce (← instantiateMVars (← inferType x))))
    guard (← isDefEq (← instantiateMVars conclusion) target)
    g.assign (mkAppN rule xs)
    (xs.toList.map (·.mvarId!)).filterM fun g => return !(← g.isAssigned)

def attemptTactic (g : MVarId) (tac : TermElabM Syntax) : MetaM (Option (List MVarId)) :=
  observing? <| Lean.Elab.Term.TermElabM.run' <| Lean.Elab.Term.withoutErrToSorry do
    let tac ← tac
    Lean.Elab.Tactic.run g (withoutRecover (evalTactic tac))

/-- The maps from a context to the contexts that it extends, beginning with itself. -/
partial def prefixes (x e : Lean.Expr) : MetaM (List Lean.Expr) := do
  let here ← mkLambdaFVars #[x] e
  let type ← whnfR (← inferType e)
  if type.isAppOf ``Sigma then return here :: (← prefixes x (← mkAppM ``Sigma.fst #[e]))
  if type.isAppOf ``Subtype then return here :: (← prefixes x (← mkAppM ``Subtype.val #[e]))
  return [here]

def step (rules : Array (Lean.Name × Lean.Name × Lean.Name)) (g : MVarId) (p : Lean.Name) (f : Lean.Expr) :
    MetaM (Option (List MVarId)) := do
  let body := f.bindingBody!.consumeMData
  let dom := f.bindingDomain!
  let maps ← withLocalDeclD `a dom fun x => prefixes x x
  for h in (← getLocalHyps).reverse do
    let some (p', f') ← parse (← inferType h) | continue
    unless p' == p do continue
    for φ in maps do
      let same ← withLocalDeclD `a dom fun x => withReducibleAndInstances do
        isDefEq (← inferType (φ.beta #[x])) f'.bindingDomain! <&&> isDefEq (f'.beta #[φ.beta #[x]]) (f.beta #[x])
      if same then
        if let some gs ← attemptTactic g do
          `(tactic| refine $(mkIdent (p ++ `comp)) (φ := $(← Lean.Elab.Term.exprToSyntax φ)) $(← Lean.Elab.Term.exprToSyntax h) ?_ ?_)
          then return gs
  let rule := attempt g f
  if body == .bvar 0 then return ← rule ``Fast.self
  unless body.hasLooseBVars do
    for name in [``Fast.const, ``FastDec.const, ``Fast.unit, ``Samples.coin] do
      if let some gs ← rule name then return gs
  if body.isLambda && !body.bindingBody!.hasLooseBVar 0 then
    if let some gs ← attemptTactic g `(tactic| (refine Fast.blank fun _ => ?_; (repeat with_reducible apply IsBlank.const)
                                                with_reducible first
                                                  | exact isBlank_zero | exact isBlank_false | exact isBlank_nil | exact isBlank_none))
      then return gs
  let k := key f
  for (p', k', name) in rules do
    if p' == p && k' == k then
      if let some gs ← rule name then return gs
  if let .app F i := body then
    if p == ``Fast && (F.getAppFn.isBVar || F.getAppFn.isFVar || (← isProjectionFn k) && ((← getProjectionFnInfo? k).all (!·.fromClass))) then
      let matrix ← withLocalDeclD `a dom fun x => do return (← whnfR (← inferType (F.instantiate1 x))).isAppOf ``Matrix
      let name := mkIdent (if matrix then ``Fast.row else ``Fast.app)
      return ← attemptTactic g do
        let F ← Lean.Elab.Term.exprToSyntax (.lam `a dom F .default)
        let i ← Lean.Elab.Term.exprToSyntax (.lam `a dom i .default)
        `(tactic| refine $name $F $i ?_ ?_)
  return none

partial def solve (rules : Array (Lean.Name × Lean.Name × Lean.Name)) (g : MVarId) : MetaM (List MVarId) :=
  withIncRecDepth <| g.withContext do
    let some (p, f) ← parse (← g.getType) |
      return (← attemptTactic g `(tactic| (try simp only [Sigma.forall, Subtype.forall]) <;> intros <;>
        (repeat first | refine le_share ‹_› ?_ | refine le_share_list ‹_› ?_) <;>
        (try first | with_reducible exact Nat.le_refl _ | omega))).getD [g]
    let some gs ← step rules g p f | return [g]
    return (← gs.mapM (solve rules)).flatten

/-- Proves `Fast`, `FastDec` and `Samples` by the shape of the function, and leaves the inequalities between times. -/
elab "fast" : tactic => do
  evalTactic (← `(tactic| try dsimp only))
  let rules ← (← labelled `fast_rule).filterMapM fun name => do
    forallTelescope (← getConstVal name).type fun _ t => do
      return (← parse t).map fun (p, f) => (p, key f, name)
  liftMetaTactic (solve rules)

end Tactic

end

end Complexity.WordRAM
