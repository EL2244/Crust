import Lean.Elab.Tactic.Basic
import Lean.LabelAttribute
import EKEX.Cost.Attribute
import Lean.Meta.Tactic.Simp.Main
import Lean.Meta.Tactic.Assumption

/-! # The tactic `circuit`

It proves `HasCirc f s`, `Samples K s`, and bounds `e ≤ s` on sizes, by following the shape of the term and adding up the
costs. It looks at the head of the term, and uses a hypothesis or a rule with the attribute `circuit`. A rule is a fact of one of
these forms, an equation that rewrites the term, or a definition to unfold. Whatever a loop would compute again in each pass is
computed once before it. If no rule fits, the tactic goes through all values of a subterm of a small type.

The structural rules, which it knows by name, are in the files Circuits and Samplers. -/

namespace EKEX.CircuitTactic
open Lean Meta Elab Tactic

inductive Kind | circ | samples | counts | size | rewrite | unfold
  deriving BEq, Inhabited

/-- The name of a structural rule. -/
def Kind.rule (n : Name) : Kind → Name
  | .samples => `EKEX.Samples ++ n
  | .counts => `EKEX.Counts ++ n
  | _ => `EKEX.Circuit ++ n

/-- The kind of a goal, and the term that it is about. Its last argument is the cost. -/
def subject? (t : Expr) : Option (Kind × Expr) :=
  if t.isAppOfArity `Complexity.HasCirc 6 then some (.circ, t.getArg! 4)
  else if t.isAppOfArity `EKEX.Samples 6 then some (.samples, t.getArg! 4)
  else if t.isAppOfArity `EKEX.Counts 5 then some (.counts, t.getArg! 2)
  else if t.isAppOfArity ``LE.le 4 && (t.getArg! 0).isConstOf ``Nat then some (.size, t.getArg! 2)
  else none

def head (e : Expr) : Name :=
  match e.getAppFn with
  | .const n _ => n
  | .fvar v => v.name
  | .forallE .. => `all
  | _ => .anonymous

structure Rule where
  kind : Kind
  head : Name
  arity : Nat
  /-- The rule has no premise about a function of the input, so it can be applied after any circuit. -/
  plain : Bool := true
  /-- Some premise is used once for each value of an index. -/
  loops : Bool := false
  proof : MetaM Expr

def premisesOf : Expr → List Expr
  | .forallE _ d b _ => d :: premisesOf b
  | _ => []

def Rule.of? (type : Expr) (proof : MetaM Expr) : Option Rule :=
  let goal := type.getForallBody.consumeMData
  let inner := (premisesOf type).filter fun d => (subject? d.getForallBody).any (·.1 != .size)
  let make (kind : Kind) (e : Expr) (more : Nat) : Rule :=
    ⟨kind, CircuitTactic.head e, e.getAppNumArgs + more, inner.isEmpty, inner.any (·.isForall), proof⟩
  match subject? goal with
  | some (.size, e) => some (make .size e 0)
  | some (kind, .lam _ _ body _) => some (make kind body 0)
  | some (kind, f) => some (make kind f 1)
  | none => if goal.isEq || goal.isAppOfArity ``Iff 2 then some (make .rewrite goal.appFn!.appArg! 0) else none

/-- The rules, and the side goals that are left to the user. -/
abbrev M := ReaderT (Array Rule) (StateRefT (Array MVarId) MetaM)

def rulesFor (e : Expr) : M (Array Rule) := do
  let n := head e
  return (← read).filter (·.head == n)

def normalize (e : Expr) : MetaM Expr := do
  let e ← Core.transform (← instantiateMVars e) (post := fun t => return .done t.consumeMData.headBeta)
  return (← dsimp e (← Simp.mkContext { instances := true, zetaDelta := true })).1

partial def eval (e : Expr) : Option Nat :=
  let binary (f : Nat → Nat → Option Nat) : Option Nat := do f (← eval e.appFn!.appArg!) (← eval e.appArg!)
  if let .mdata _ e := e then eval e
  else if let .lit (.natVal n) := e then some n
  else if e.isAppOfArity ``OfNat.ofNat 3 then eval (e.getArg! 1)
  else if e.isAppOfArity ``HAdd.hAdd 6 then binary fun a b => some (a + b)
  else if e.isAppOfArity ``HMul.hMul 6 then binary fun a b => some (a * b)
  else if e.isAppOfArity ``HPow.hPow 6 then binary fun a b => if b ≤ 256 then some (a ^ b) else none
  else if e.isAppOfArity ``Nat.log2 1 then (eval e.appArg!).map Nat.log2
  else none

/-- A premise that no rule proves. It is an inequality between numerals, or a hypothesis, or it is left as a goal. -/
def sideGoal (t : Expr) : M Expr := do
  if let some (.size, a) := subject? t then
    if let (some m, some n) := (eval a, eval t.appArg!) then
      if m ≤ n then return mkApp3 (mkConst ``Nat.le_of_ble_eq_true) a t.appArg! (← mkEqRefl (mkConst ``Bool.true))
  if let some h ← withReducible (findLocalDeclWithType? t) then return .fvar h
  let g ← mkFreshExprSyntheticOpaqueMVar t
  modify (·.push g.mvarId!)
  return g

def instance? (c : Name) (type : Expr) : MetaM (Option Expr) := do
  try synthInstance? (← mkAppOptM c #[type]) catch _ => return none

/-- A type with so few elements that a circuit can go through all of them. -/
partial def isSmall (type : Expr) : MetaM Bool := do
  let t ← whnfR type
  let n := head t
  if [``Bool, ``PUnit, ``Fin, `ZMod, `Complexity.Hot].contains n then return true
  if [``Option, ``Sum, ``Prod].contains n then return ← t.getAppArgs.allM isSmall
  if n == ``Subtype then return ← isSmall (t.getArg! 0)
  return (← instance? (if t.isFVar then `Fintype else `EKEX.Coordinates) t).isSome

/-- The term is made of bits. A function counts only if its table is short. -/
def isData (e : Expr) : MetaM Bool := do
  let t ← inferType e
  if let .forallE _ d _ _ ← whnfR t then unless ← isSmall d do return false
  return !t.isSort && (← instance? `Complexity.Bits t).isSome

/-- If elements are written as their images under `g`: the type of the images, its instance, and `g`. -/
def written? (inst : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let .app _ (.lam _ _ (.lam n d b i) _) ← whnfI inst | return none
  unless b.isAppOfArity `Complexity.Bits.bit 4 && b.getArg! 2 == .bvar 1 do return none
  return some (b.getArg! 0, b.getArg! 1, .lam n d b.appArg! i)

/-- The explicit arguments of a term, or what it binds. -/
def parts (e : Expr) : MetaM (Array Expr) := do
  match e with
  | .lam _ _ b _ => return #[b]
  | .forallE _ d b _ => return #[d, b]
  | _ =>
    let .const c _ := e.getAppFn | return e.getAppArgs
    let mut t := (← getConstVal c).type
    let mut found := #[]
    for a in e.getAppArgs do
      if !t.isForall || t.bindingInfo!.isExplicit then found := found.push a
      if t.isForall then t := t.bindingBody!
    return found

def isComponent (e : Expr) : Bool := e.isAppOfArity ``Prod.fst 3 || e.isAppOfArity ``Prod.snd 3

def project (e : Expr) : Expr :=
  if isComponent e && e.appArg!.isAppOfArity ``Prod.mk 4 then e.appArg!.getArg! (if e.isAppOf ``Prod.fst then 2 else 3) else e

/-- The term only selects some bits of the input. -/
partial def isPath (x : FVarId) (e : Expr) : Bool :=
  e.isFVarOf x || (isComponent e && isPath x e.appArg!) || (e.isApp && !e.appArg!.containsFVar x && isPath x e.appFn!)

/-- A subterm that lies in a loop, depends on the input, and does not depend on the index of the loop. -/
partial def invariant? (x : FVarId) (inLoop : Bool) (e : Expr) : M (Option Expr) := do
  if !e.containsFVar x || isPath x e then return none
  if inLoop then
    let mut t := e
    while t.isApp && t.hasLooseBVars && (!t.appArg!.containsFVar x || (← rulesFor t).all (·.arity < t.getAppNumArgs)) do
      t := t.appFn!
    if !t.hasLooseBVars && t.containsFVar x && !isPath x t && (t == e || (← rulesFor t).any (·.arity ≤ t.getAppNumArgs)) then
      if ← isData t then return some t
  (← parts e).findSomeM? (invariant? x (inLoop || e.isLambda || e.isForall))

/-- A subterm that depends on the input and has few possible values. -/
partial def small? (x : FVarId) (e : Expr) : M (Option Expr) := do
  let inner := ((← parts e).filter (·.containsFVar x)).reverse
  for a in inner do
    unless a.hasLooseBVars do
      let t ← inferType a
      if (← isSmall t) || (t.isConstOf ``Nat && (← rulesFor a).any (·.kind == .counts)) then return some a
  inner.findSomeM? (small? x)

/-- A tuple of unknowns, with a place for each component of `y` that `body` reads. -/
partial def unknowns (body y : Expr) : MetaM Expr := do
  if (body.find? fun e => isComponent e && e.appArg! == y).isNone then return ← mkFreshExprMVar (← inferType y)
  let part (n : Name) : MetaM Expr := do
    unknowns body ((body.find? fun e => e.isAppOfArity n 3 && e.appArg! == y).getD (← mkProjection y n.componentsRev.head!))
  let t ← whnfR (← inferType y)
  return mkAppN (.const ``Prod.mk t.getAppFn.constLevels!) (t.getAppArgs ++ #[← part ``Prod.fst, ← part ``Prod.snd])

/-- The tuple as unification has filled it in, with arbitrary values in the places that were not read. -/
partial def filled (x e : Expr) : MetaM Expr := do
  if e.isMVar then
    let t ← instantiateMVars (← inferType e)
    if ← isDefEq t (← inferType x) then return x
    return ← mkOfNonempty t
  if e.isAppOfArity ``Prod.mk 4 then return mkApp2 e.appFn!.appFn! (← filled x (e.getArg! 2)) (← filled x e.appArg!)
  return e

/-- The types are compared first, so that notation which several types share is never unfolded. -/
def unify (pattern e : Expr) : MetaM Bool := do
  for a in pattern.getAppArgs, b in e.getAppArgs do
    let t ← inferType b
    if t.isSort && !t.isProp then
      unless ← isDefEq a b do return false
  withReducibleAndInstances (isDefEq pattern e)

def findInstances (args : Array Expr) (infos : Array BinderInfo) : MetaM Bool := do
  for a in args, i in infos do
    if i.isInstImplicit && !(← a.mvarId!.isAssigned) then
      let .some v ← trySynthInstance (← instantiateMVars (← inferType a)) | return false
      unless ← isDefEq a v do return false
  return true

/-- From a circuit for a tuple, one for its component with the given head. -/
partial def component? (name : Name) (tuple proof : Expr) : MetaM (Option Expr) := do
  if head tuple.eta == name then return some proof
  unless tuple.isAppOfArity ``Prod.mk 4 do return none
  if let some p ← component? name (tuple.getArg! 2) (← mkAppM `EKEX.Circuit.first #[proof]) then return some p
  component? name tuple.appArg! (← mkAppM `EKEX.Circuit.second #[proof])

mutual

/-- Proves the goal. If its cost is still unknown, sets it. -/
partial def solve (goal : Expr) (expand := true) : M Expr := withIncRecDepth do
  let goal ← Core.betaReduce (← instantiateMVars goal)
  let some (kind, e) := subject? goal | throwError "circuit: not a goal about circuits or sizes{indentExpr goal}"
  let cost ← mkFreshExprMVar (mkConst ``Nat)
  let open' := mkApp goal.appFn! cost
  let proof ← if kind == .size then size open' e else
    withLocalDeclD `x (goal.getArg! 0) fun x => step kind open' x (e.beta #[x]) expand
  let cost ← instantiateMVars cost
  let bound := goal.appArg!
  if bound.getAppFn.isMVar then
    unless ← isDefEq bound (((eval cost).map mkNatLit).getD cost) do
      throwError "circuit: the cost{indentExpr cost}\ndepends on a bound variable in{indentExpr e}"
  let bound ← instantiateMVars bound
  let le ← match eval cost, eval bound with
    | some a, some b =>
      if a ≤ b then pure (mkApp3 (mkConst ``Nat.le_of_ble_eq_true) cost bound (← mkEqRefl (mkConst ``Bool.true)))
      else throwError "circuit: the count is {a}, between 2^{a.log2} and 2^{a.log2 + 1}, for{indentExpr e}"
    | _, _ => if cost == bound then pure (mkApp (mkConst ``Nat.le_refl) cost) else sideGoal (mkNatLE cost bound)
  if kind == .size then return mkAppN (mkConst ``Nat.le_trans) #[e, cost, bound, proof, le]
  return mkAppN (mkConst (kind.rule `mono)) (goal.getAppArgs.pop ++ #[cost, bound, proof, le])

/-- Proves the premises of a rule whose conclusion has been matched. -/
partial def premises (rule : Expr) (args : Array Expr) : M Expr := do
  let mut done := #[]
  for a in args do
    let t ← instantiateMVars (← inferType a)
    if (← a.mvarId!.isAssigned) || !(← isProp t) then done := done.push a
    else if (subject? t.getForallBody).any fun s => s.1 != .size || t.getForallBody.appArg!.getAppFn.isMVar then
      done := done.push (← forallTelescope t fun ys goal => do mkLambdaFVars ys (← solve goal))
    else done := done.push (← sideGoal (← Core.betaReduce t))
  instantiateMVars (mkAppN rule done)

/-- Applies a structural rule, with its first explicit arguments given. -/
partial def named (name : Name) (given : Array Expr) (goal : Expr) : M Expr := do
  let rule ← mkConstWithFreshMVarLevels name
  let (args, infos, conclusion) ← forallMetaTelescope (← inferType rule)
  let explicit := (args.zip infos).filterMap fun (a, i) => if i.isExplicit then some a else none
  unless ← (explicit.zip given).allM (fun (a, v) => isDefEq a v) <&&> isDefEq conclusion goal <&&> findInstances args infos do
    throwError "circuit: {name} does not apply (an instance may be missing) to{indentExpr goal}"
  premises rule args

partial def size (goal e : Expr) : M Expr := do
  let exactly (v : Expr) : M Expr := do goal.appArg!.mvarId!.assign v; return mkApp (mkConst ``Nat.le_refl) v
  if (eval e).isSome then return ← exactly e
  let mut best : Option (FVarId × Expr × Expr × Bool) := none
  for h in ← getLCtx do
    let t ← instantiateMVars h.type
    let c := t.getForallBody.consumeMData
    if h.isImplementationDetail || !(c.isAppOfArity ``LE.le 4 || c.isAppOfArity ``LT.lt 4 || c.isEq) then continue
    unless (c.getArg! 0).isConstOf ``Nat && head c.appFn!.appArg! == head e do continue
    let (args, _, c) ← forallMetaTelescope t
    let c := c.consumeMData
    unless ← withReducibleAndInstances (isDefEq c.appFn!.appArg! e) do continue
    unless ← args.allM fun a => a.mvarId!.isAssigned <||> withReducible a.mvarId!.assumptionCore do continue
    let v ← instantiateMVars c.appArg!
    if (v.find? (· == e)).isSome then continue
    let p ← instantiateMVars (mkAppN h.toExpr args)
    let p := if c.isEq then mkApp3 (mkConst ``Nat.le_of_eq) e v p
      else if c.isAppOf ``LT.lt then mkApp3 (mkConst ``Nat.le_of_lt) e v p else p
    if best.all fun b => (eval b.2.1).all fun old => (eval v).any (· < old) then best := some (h.fvarId, v, p, c.isEq)
  if let some (h, v, p, isEq) := best then
    let saved ← get
    let next ← mkFreshExprMVar (mkConst ``Nat)
    let q ← withLCtx' ((← getLCtx).modifyLocalDecl h (·.setKind .implDetail)) (solve (mkNatLE v next))
    if !isEq && (← get).size > saved.size then
      set saved; goal.appArg!.mvarId!.assign v; return p
    goal.appArg!.mvarId!.assign next
    return mkAppN (mkConst ``Nat.le_trans) #[e, v, next, p, q]
  if e.isAppOfArity `Complexity.len 2 then
    if let some (t, inst, _) ← written? e.appArg! then return ← solve (mkNatLE (mkApp2 e.getAppFn t inst) goal.appArg!)
  for r in ← rulesFor e do
    if r.kind != .size then continue
    let rule ← r.proof
    let (args, infos, conclusion) ← forallMetaTelescope (← inferType rule)
    if ← withReducibleAndInstances (isDefEq (conclusion.getArg! 2) e) <&&> findInstances args infos then
      goal.appArg!.mvarId!.assign conclusion.appArg!
      return ← premises rule args
  unless e.hasFVar do
    if let some n := eval (← whnfD e) then return ← exactly (mkNatLit n)
  goal.appArg!.mvarId!.assign (mkNatLit (2 ^ 14))
  sideGoal (← instantiateMVars goal)

/-- Tries one rule on the function `fun x => body`. -/
partial def attempt (r : Rule) (kind : Kind) (goal x body : Expr) : M (Option Expr) := do
  let instead (new : Expr) : M (Option Expr) := do some <$> solve (← restate kind goal x (← normalize new))
  if r.kind == .unfold then
    let some new ← unfoldDefinition? body | return none
    return ← instead new
  if r.arity != body.getAppNumArgs || (r.kind != kind && r.kind != .rewrite) then return none
  let saved ← getMCtx
  let rule ← r.proof
  let inner ← getLCtx
  let outer := inner.erase x.fvarId!
  let (args, infos, conclusion) ←
    withLCtx' (if r.kind == .rewrite then inner else outer) (do forallMetaTelescope (← inferType rule))
  let conclusion := conclusion.consumeMData
  if r.kind == .rewrite then
    if ← unify conclusion.appFn!.appArg! body <&&> findInstances args infos then
      let eq ← premises rule args
      let eq ← (if conclusion.isEq then pure eq else mkPropExt eq : MetaM Expr)
      let eq ← mkLambdaFVars #[x] eq
      let new ← restate kind goal x (← normalize conclusion.appArg!)
      let proof ← solve new
      return some (mkAppN (mkConst (kind.rule `congr)) (new.getAppArgs ++ #[← mkLambdaFVars #[x] body, proof, eq]))
  else if r.plain then
    let some (_, g) := subject? conclusion | return none
    let pattern ← withLocalDeclD `y (conclusion.getArg! 0) fun y => unknowns (g.beta #[y]) y
    let lhs ← Core.transform (g.beta #[pattern]) (post := fun t => pure (.done (project t)))
    if ← (pure (kind == .counts) <||> isDefEq (conclusion.getArg! 1) (goal.getArg! 1)) <&&> unify lhs body then
      let argument ← filled x (← instantiateMVars pattern)
      if ← findInstances args infos then
        let hg ← premises rule args
        return some (← named (kind.rule `after) #[hg, ← mkLambdaFVars #[x] (← normalize argument)] goal)
  else
    let some (_, g) := subject? conclusion | return none
    -- The way in which a condition is decided is taken from the goal, whatever it is.
    for a in (g.beta #[x]).getAppArgs, b in body.getAppArgs do
      if let .app (.mvar m) _ := a.headBeta.eta then
        if [``Decidable, ``DecidablePred].contains (head (← m.getType).getForallBody) then m.assign (← mkLambdaFVars #[x] b)
    if ← unify conclusion (← restate kind goal x body) <&&> findInstances args infos then
      return some (← withLCtx' outer (premises rule args))
  setMCtx saved
  return none

/-- The goal with `fun x => body` as its function. -/
partial def restate (kind : Kind) (goal x body : Expr) : M Expr :=
  return mkAppN goal.getAppFn (goal.getAppArgs.set! (if kind == .counts then 2 else 4) (← mkLambdaFVars #[x] body))

partial def step (kind : Kind) (goal x body : Expr) (expand : Bool) : M Expr := do
  let v := x.fvarId!
  let fn (e : Expr) : MetaM Expr := mkLambdaFVars #[x] e
  let circ (t inst e : Expr) : M Expr := do
    solve (mkAppN goal.getAppFn #[goal.getArg! 0, t, goal.getArg! 2, inst, ← fn e, goal.appArg!])
  let alone (e : Expr) (expand : Bool) : M Expr := do
    solve (mkApp (← mkAppM `Complexity.HasCirc #[← fn e]) (← mkFreshExprMVar (mkConst ``Nat))) expand
  unless body.containsFVar v || kind == .samples do return ← named (kind.rule `const) #[body] goal
  if body == x then return ← named `EKEX.Circuit.input #[] goal
  let rules := (← rulesFor body).filter (·.kind != .size)
  if body.isLambda || rules.any fun r => r.loops && r.arity == body.getAppNumArgs then
    if let some t ← invariant? v false body then
      let g ← withLocalDeclD `y (← mkAppM ``Prod #[goal.getArg! 0, ← inferType t]) fun y => do
        let (input, value) := (← mkAppM ``Prod.fst #[y], ← mkAppM ``Prod.snd #[y])
        mkLambdaFVars #[y] (body.replace fun e => if e == t then some value else if e == x then some input else none)
      if ← isTypeCorrect g then
        -- A set that cannot be written down may still be tested element by element.
        let isSet := (← inferType t).isAppOf `Finset
        if let some first ← tryCatch (some <$> alone t true) (fun e => if isSet then pure none else throw e) then
          return ← named (kind.rule `share) #[← fn t, g, first] goal
  if body.isLambda then return ← named `EKEX.Circuit.table #[← fn body] goal
  for r in rules do
    if let some proof ← attempt r kind goal x body then return proof
  unless body.containsFVar v do return ← named `EKEX.Samples.const #[body] goal
  if kind == .circ then
    if (← isConstructorApp body) then
      if let some (t, inst, g) ← written? (goal.getArg! 3) then return ← circ t inst (← normalize (g.beta #[body]))
    if let some info ← getProjectionFnInfo? (head body) then
      if !info.fromClass && body.getAppNumArgs == info.numParams + 1 then
        let s ← inferType body.appArg!
        if let some bits ← instance? `Complexity.Bits s then
          if let some (t, inst, g) ← written? bits then
            let whole ← circ s bits body.appArg!
            let tuple ← Core.betaReduce (g.beta #[body.appArg!])
            let whole ← mkExpectedTypeHint whole (mkAppN goal.getAppFn #[goal.getArg! 0, t, goal.getArg! 2, inst, ← fn tuple, goal.appArg!])
            if let some proof ← component? (head body) tuple (← instantiateMVars whole) then return proof
    if expand && rules.any (·.arity > body.getAppNumArgs) then
      if let .forallE n d _ _ ← whnfD (goal.getArg! 1) then
        return ← named `EKEX.Circuit.table #[← fn (.lam n d (.app body (.bvar 0)) .default)] goal
    if let .app f i := body then
      let field := (← getProjectionFnInfo? (head f)).any fun info => !info.fromClass
      if !i.containsFVar v && (field || isPath v f || rules.any (·.arity < body.getAppNumArgs)) then
        if ← isData f then return ← named `EKEX.Circuit.entry #[← alone f false, i] goal
  if body.isAppOf `EKEX.caseOn then throwError "circuit: an instance of Bits, Faithful or Fintype is missing for{indentExpr body}"
  let some a ← small? v body | throwError "circuit: no rule for{indentExpr body}\nas a function of {x} : {goal.getArg! 0}"
  let branch ← withLocalDeclD `value (← inferType a) fun w => mkLambdaFVars #[w] (body.replace fun e => if e == a then some w else none)
  unless ← isTypeCorrect branch do throwError "circuit: cannot go through the values of{indentExpr a}\nin{indentExpr body}"
  solve (← restate kind goal x (← mkAppM `EKEX.caseOn #[a, branch]))

end

elab "circuit_rules" : tactic => withMainContext do
  withOptions (fun o => (o.setBool `backward.isDefEq.respectTransparency false)) do
  withTheReader Core.Context (fun c => { c with maxRecDepth := max c.maxRecDepth 4000 }) do
  let mut rules : Array Rule := #[]
  for h in ← getLCtx do
    let t ← instantiateMVars h.type
    if !h.isImplementationDetail && (subject? t.getForallBody.consumeMData).any (·.1 != .size) then
      let t ← normalize t
      if let some r := Rule.of? t (mkExpectedTypeHint h.toExpr t) then rules := rules.push r
  rules := rules.reverse
  for name in (← labelled `circuit).reverse do
    rules := rules.push <| (Rule.of? (← getConstVal name).type (mkConstWithFreshMVarLevels name)).getD
      { kind := .unfold, head := name, arity := 0, proof := pure default }
  let main ← getMainGoal
  let goal ← normalize (← main.getType)
  let (proof, left) ← (((solve goal).run rules).run #[] : MetaM _)
  main.assign proof
  replaceMainGoal left.toList

end EKEX.CircuitTactic

/-- Builds a circuit and counts its gates. `circuit [f, h]` first unfolds `f` and rewrites with `h`. -/
syntax (name := circuitTactic) &"circuit" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| circuit) => `(tactic| (circuit_rules <;> try omega))
  | `(tactic| circuit [$ts,*]) => `(tactic| ((try simp (config := { unfoldPartialApp := true }) only [$[$ts:simpLemma],*]) <;> circuit))
