import WhiteBox.Background.Power

/-!
# The tactic `relative`

It proves `Time` and `Sample` as the shared library's `ptime` proves `PTime` and `PSample`. A *call* is a use of an algorithm
for which there is a hypothesis or a rule about `Time` or `Sample`. The tactic gives the result of each call a name, until
what remains needs no oracle and is left to `ptime`.
-/

namespace WhiteBox.Relative
open Lean Meta Elab Tactic Complexity Complexity.Tactic

/-- The constant or variable at the head of an application. -/
def head (t : Expr) : Name :=
  match t.getAppFn with
  | .const c _ => c
  | .fvar x => x.name
  | _ => .anonymous

/-- The number of arguments of the algorithm that a rule is about. -/
def arity (r : Rule) : MetaM Nat := withNewMCtxDepth do
  forallTelescope (← instantiateMVars (← inferType (← r.proof))) fun _ conclusion => do
    return ((← subject conclusion).map (·.bindingBody!.getAppNumArgs)).getD 0

def hasCall (calls : Array (Rule × Nat)) (t : Expr) : Bool :=
  (t.find? fun s => (s.isConst || s.isFVar) && calls.any (·.1.head == head s)).isSome

def applyTo (g : MVarId) (rule : Name) (arguments : Array Expr) : MetaM (List MVarId) := do
  let arguments ← arguments.mapM fun x => Term.TermElabM.run' (Term.exprToSyntax x)
  return (← runTactic g (← `(tactic| apply $(mkIdent rule) $arguments*))).1

/-- Names a call inside the family `f`, or a table whose entries need calls. -/
def nameCall? (calls : Array (Rule × Nat)) (g : MVarId) (p : Name) (f : Expr) : MetaM (Option (List MVarId)) := do
  let parts ← lambdaBoundedTelescope f 1 fun a body => do
    let some s := body.find? fun s => s != body && !s.hasLooseBVars &&
      (s.isLambda && hasCall calls s || calls.any fun (r, n) => r.head == head s && n == s.getAppNumArgs) | return none
    withLocalDeclD `x (← inferType s) fun x => do
      return some #[← mkLambdaFVars a s, ← mkLambdaFVars (a.push x) ((← kabstract body s).instantiate1 x)]
  parts.mapM (applyTo g (p ++ `name))

partial def solve (rules : Array Rule) (calls : Array (Rule × Nat)) (g : MVarId) : MetaM (List MVarId) := do
  (← step rules [] g).flatMapM fun g => g.withContext do
    let next (gs : List MVarId) := gs.flatMapM (solve rules calls)
    let t ← tidy (← g.getType)
    let some (p, _, _) ← goal? t | return [g]
    let some f ← subject t | return [g]
    unless p == ``Time || p == ``Sample do return [g]
    unless hasCall calls f do
      return ← next (← applyTo g (if p == ``Time then ``Time.of_ptime else ``Sample.of_psample) #[])
    if let some gs ← nameCall? calls g p f then return ← next gs
    if f.bindingBody!.isLambda then return ← next (← applyTo g ``Time.lam #[f])
    step (calls.map (·.1) ++ rules) [] g

/-- As for `ptime`, the rules are the given terms, the hypotheses and the theorems tagged `@[ptime]`. -/
syntax "relative" (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| relative $[[$terms,*]]?) => withMainContext do
    let mut given : Array Rule := #[]
    for t in (terms.map (·.getElems)).getD #[] do
      let proof ← Tactic.elabTerm t none
      given := given ++ (← mkRule (pure proof)).toArray
    for d in ← getLCtx do
      if !d.isImplementationDetail && (← isProp d.type) then given := given ++ (← mkRule (pure d.toExpr)).toArray
    let tagged ← (← labelled `ptime).filterMapM fun c => mkRule (mkConstWithFreshMVarLevels c)
    let (calls, rules) := given.partition fun r => r.pred == ``Time || r.pred == ``Sample
    let (taggedCalls, taggedRules) := tagged.partition (·.pred == ``Time)
    let calls ← (calls ++ taggedCalls).mapM fun r => return (r, ← arity r)
    liftMetaTactic fun g => do
      let before ← getMVars (← g.getType)
      let gs ← solve (rules ++ taggedRules) calls g
      for _ in [0:2] do
        for m in ← getMVars (.mvar g) do
          unless before.contains m do discard <| fillInst m
      gs.filterM fun g => return !(← g.isAssigned)

end WhiteBox.Relative
