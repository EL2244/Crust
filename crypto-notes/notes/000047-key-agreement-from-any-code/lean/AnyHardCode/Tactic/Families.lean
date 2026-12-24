import Shared.Complexity.PolyTime.Calculus.Tactic

/-! # Following the shape of a family

A claim about cost, such as "this takes polynomial time" or "this has size Õ(n²)", is a claim about a family of values
`fun a => f a`, since its constants must not depend on `a`. When a proof descends below a binder, the bound variable
joins the parameters, which become a nested pair.

Unifying such statements is slow. So our tactics look at a single member `f a` of the family, with the bound variables in
the local context, and they pack these into a tuple only to write down the proof. To apply a rule to a single member, they
read it for constant families.

Nothing in this folder need be trusted. It only writes proofs for the kernel to check. -/

namespace AnyHardCode.Tactic
open Lean Meta Complexity

/-! ## Scopes -/

/-- The parameter, followed by the variables and conditions that were met on the way into a term. -/
structure Scope where
  level : Level
  vars : Array Expr
  /-- The instance of `Coded` for each variable. -/
  codings : Array Expr := #[default]
  /-- The type of all the variables together. -/
  type : Expr
  tuple : Expr
  /-- Each variable as a component of the bound variable 0. -/
  parts : Array Expr := #[.bvar 0]
  /-- The code of such tuples, as a function. -/
  code : Expr
  /-- The code of `tuple`. -/
  tree : Expr
deriving Inhabited

/-- The family of the values of `x`. -/
def Scope.family (s : Scope) (x : Expr) : Expr :=
  (Expr.lam `a s.type ((x.abstract s.vars).instantiateRev s.parts) .default).eta

/-- One more variable or condition. -/
def Scope.push (s : Scope) (x coding : Expr) : MetaM Scope := do
  let X ← inferType x
  let fiber := s.family X
  let grow (pair : Name) (levels : List Level) (code tree : Expr) : Scope :=
    { s with
      vars := s.vars.push x, codings := s.codings.push coding, code, tree
      type := mkApp2 (.const pair levels) s.type fiber
      tuple := mkApp4 (.const (pair ++ `mk) levels) s.type fiber s.tuple x
      parts := (s.parts.map (·.instantiate1 (.proj pair 0 (.bvar 0)))).push (.proj pair 1 (.bvar 0)) }
  if ← isProp X then return grow ``Subtype [s.level.succ] (mkApp3 (.const ``sub [s.level]) s.type s.code fiber) s.tree
  return grow ``Sigma [s.level, 0] (mkApp4 (.const ``ext [s.level]) s.type s.code fiber (s.family coding))
    (mkApp2 (.const ``Complexity.Tree.node []) s.tree (mkApp3 (.const ``Coded.enc []) X coding x))

/-- The least part of the scope `s` in which `t` makes sense. -/
def Scope.restrict (s root : Scope) (t : Expr) : MetaM Scope := do
  let mut used := collectFVars {} t
  let mut kept := []
  for i in (List.range' 1 (s.vars.size - 1)).reverse do
    if used.fvarSet.contains s.vars[i]!.fvarId! then
      used := collectFVars (collectFVars used (← inferType s.vars[i]!)) s.codings[i]!
      kept := i :: kept
  if kept.length + 1 == s.vars.size then return s
  kept.foldlM (fun r i => r.push s.vars[i]! s.codings[i]!) root

/-! ## Goals -/

/-- What a tactic keeps while it runs. -/
structure Context where
  root : Scope
  /-- Placeholders for the type of the parameters and for their code. A *goal* is a statement about constant families over
  these. -/
  (type code : Expr)
  /-- The rules, by their attribute, their predicate, and the head of what they are about. -/
  rules : Std.HashMap (Name × Name × Name) (Array Name)
  /-- The hypotheses, each with its predicate, its head, its statement and its pattern. -/
  facts : Array (Name × Name × Expr × Expr × Expr) := #[]
  known : IO.Ref (Std.HashMap Expr (Except Exception Expr))

abbrev M := ReaderT Context MetaM

/-- Computes `x` only once for each `key`. -/
def remember (key : Expr) (x : M Expr) : M Expr := do
  let known := (← read).known
  if let some result := (← known.get)[key]? then return ← ofExcept result
  known.modify (·.insert key (.error (.error .missing m!"circular goal{indentExpr key}")))
  let result ← try Except.ok <$> x catch e => pure (.error e)
  known.modify (·.insert key result)
  ofExcept result

/-- The binders of a predicate. The first is the type of the parameters. -/
def binders (p : Name) : MetaM (Array (Expr × BinderInfo)) := do
  let rec go : Expr → Array (Expr × BinderInfo) → Array (Expr × BinderInfo)
    | .forallE _ d b info, found => go b (found.push (d, info))
    | _, found => found
  return go (← getConstVal p).type #[]

/-- The position of the family that a predicate is about: its second explicit argument. -/
def subjectIndex (p : Name) : MetaM Nat := do
  return ((← binders p).zipIdx.filter (·.1.2.isExplicit))[1]?.elim 0 (·.2)

/-- The position of the code of the parameters, or of their type if the predicate mentions no code. -/
def frameIndex (p : Name) : MetaM Nat := do
  return ((← binders p).findIdx? fun (d, _) => d.isForall && d.bindingBody!.isConstOf ``Complexity.Tree).getD 0

/-- The predicate of a goal. -/
def predicate (t : Expr) : Name := t.getAppFn.constName

/-- The term that a goal is about. -/
def subject (t : Expr) : MetaM Expr := return (t.getArg! (← subjectIndex (predicate t))).bindingBody!.consumeMData

/-- The same goal about `x`. -/
def withSubject (t x : Expr) : M Expr := do
  return mkAppN t.getAppFn (t.getAppArgs.set! (← subjectIndex (predicate t)) (.lam `a (← read).type x .default))

/-- The symbol at the head of a term. -/
def head (x : Expr) : Name := Complexity.Tactic.key .anonymous (.lam `a x x .default)

/-- Replaces the constant families among the arguments of `t` by the true families. -/
def Scope.close (s : Scope) (t : Expr) : M Expr := do
  let c ← read
  return mkAppN t.getAppFn <| t.getAppArgs.map fun x =>
    if x == c.type then s.type else if x == c.code then s.code
    else if x.isLambda && x.bindingDomain! == c.type then s.family x.bindingBody! else x

/-- Evaluates a chain of projections of a tuple. -/
partial def component? (t : Expr) : Option Expr := do
  let (i, x) ← match t with
    | .proj _ i x => some (i, x)
    | mkApp3 (.const c _) _ _ x =>
      if c == ``Sigma.fst || c == ``Subtype.val then some (0, x)
      else if c == ``Sigma.snd || c == ``Subtype.property then some (1, x) else none
    | _ => none
  let x := (component? x).getD x
  guard (x.isAppOfArity ``Sigma.mk 4 || x.isAppOfArity ``Subtype.mk 4)
  return x.getArg! (2 + i)

/-- The member of a family at the variables of the scope. -/
def Scope.member (s : Scope) (f : Expr) : MetaM Expr := do
  let plain := s.vars.size == 1 || f.isLambda && !f.bindingBody!.hasLooseBVars
  let x := f.beta #[s.tuple]
  return (← instantiateMVars (if plain then x else x.replace component?)).eta

/-- Splits parameters into their base, and the types and codings of the variables that were added to it. -/
partial def layers (frame : Expr) (found : List (Expr × Expr) := []) : Expr × List (Expr × Expr) :=
  match frame.getAppFnArgs with
  | (``ext, #[_, inner, X, coding]) => layers inner ((X, coding) :: found)
  | (``sub, #[_, inner, X]) | (``Sigma, #[inner, X]) | (``Subtype, #[inner, X]) => layers inner ((X, X) :: found)
  | _ => (frame, found)

/-- Turns a statement into a goal, by adding the variables of its parameters to the scope. -/
def enter {β : Type} (s : Scope) (t : Expr) (k : Scope → Expr → M β) : M β := do
  let c ← read
  let types ← binders (predicate t)
  let frame ← frameIndex (predicate t)
  let rec go (s : Scope) : List (Expr × Expr) → M β
    | (X, coding) :: rest => do
      let coding ← s.member coding
      withLocalDeclD `x (← s.member X) fun x => do go (← s.push x coding) rest
    | [] => do
      k s <| mkAppN t.getAppFn <| ← t.getAppArgs.mapIdxM fun i x => do
        if i == 0 then return c.type
        if i == frame then return c.code
        unless types[i]!.1.isForall && types[i]!.1.bindingDomain! == .bvar (i - 1) do return ← instantiateMVars x
        return .lam `a c.type (← s.member x) .default
  go s (layers (t.getArg! frame)).2

/-! ## Rules

A *pattern* is a function of some unknowns. Its body is an application of a goal to whatever is needed to prove it. -/

/-- The pattern of a rule, read for constant families. It matches nothing if the rule is for another universe. -/
partial def pattern (rule : Name) : M Expr := remember (.const rule []) do
  let c ← read
  let info ← getConstVal rule
  let conclusion := info.type.getForallBody
  let position (i : Nat) := info.type.getNumHeadForalls - 1 - (conclusion.getArg! i).bvarIdx!
  let frame := position (← frameIndex (predicate conclusion))
  let rec go (proof type : Expr) (unknowns : Array Expr) : M Expr := do
    let .forallE name d body kind := type | mkLambdaFVars unknowns (.app (← Core.betaReduce type) proof)
    let next (x : Expr) := go (proof.app x) (body.instantiate1 x)
    if proof.getAppNumArgs == position 0 then
      return ← if ← isDefEq d (← inferType c.type) then next c.type unknowns else pure default
    if proof.getAppNumArgs == frame then return ← next c.code unknowns
    let d ← Core.betaReduce d.cleanupAnnotations
    if d.isForall && d.bindingDomain! == c.type && !d.bindingBody!.hasLooseBVars then
      withLocalDecl name kind d.bindingBody! fun x => next (.lam `a c.type x .default) (unknowns.push x)
    else withLocalDecl name kind d fun x => next x (unknowns.push x)
  let proof ← mkConstWithFreshMVarLevels rule
  let result ← go proof (← inferType proof) #[]
  for u in (← instantiateMVars proof).constLevels! do
    if let .mvar m := u then assignLevelMVar m 0
  instantiateMVars result

/-- Assigns the unknowns that are arguments of `p`, without comparing any types. -/
def assignArgs (p t : Expr) : MetaM Unit := do
  let set (x y : Expr) : MetaM Unit := do
    if let .mvar m := x.eta then unless ← m.isAssigned do m.assign y
  if p.isMVar then set p t
  else if p.getAppFn.isMVar then
    if p.isApp && t.isApp && p.appArg!.isMVar then
      if ← isDefEq (← inferType p.appFn!) (← inferType t.appFn!) then set p.appFn! t.appFn!; set p.appArg! t.appArg!
  else if p.getAppNumArgs == t.getAppNumArgs then
    for x in p.getAppArgs, y in t.getAppArgs do set x y

/-- Matches a pattern with a goal. The result is its unknowns, and the argument in its body. -/
def matching (goal pattern : Expr) (mode : TransparencyMode) : OptionT M (Array Expr × Expr) := do
  let c ← read
  let (unknowns, kinds, .app claim rest) ← lambdaMetaTelescope pattern | failure
  let types ← binders (predicate goal)
  let isFamily (x : Expr) := x.isLambda && x.bindingDomain! == c.type
  let value (t : Expr) (i : Nat) := let x := t.getArg! i; if isFamily x then x.bindingBody!.consumeMData else x
  let first ← subjectIndex (predicate goal)
  -- Implicit arguments that the subject determines are left for the kernel to compare.
  for i in first :: (List.range types.size).erase first do
    let p ← instantiateMVars (value claim i)
    if types[i]!.2.isExplicit || p.hasExprMVar && !(p.isApp && p.getAppFn.isMVar) then
      if p.isMVar || i == first then assignArgs p (value goal i)
      let mode := if types[i]!.2.isExplicit then mode else .default
      guard (← withTransparency mode (isDefEq (← instantiateMVars p) (value goal i)))
  for x in unknowns, kind in kinds do
    if kind.isInstImplicit && !(← x.mvarId!.isAssigned) then guard (← Complexity.Tactic.fillInst x.mvarId!)
  return (unknowns, rest)

/-- Matches a rule with a goal. The result is its unknowns, and the rule applied to them. -/
def matchRule (s : Scope) (goal : Expr) (rule : Name) (mode : TransparencyMode) : OptionT M (Array Expr × Expr) := do
  let (unknowns, proof) ← matching goal (← pattern rule) mode
  -- What the rule takes to be fixed must not depend on the parameters.
  for x in proof.getAppArgs do
    if x.isMVar then guard !((← instantiateMVars x).abstract s.vars).hasLooseBVars
  return (← unknowns.filterM fun x => return !(← x.mvarId!.isAssigned), proof)

/-- Whether a hypothesis of a rule is a statement about families. -/
def isStatement (t : Expr) : M Bool := return t.isApp && (t.getArg! 0).containsFVar (← read).type.fvarId!

/-- Proves the hypotheses of a matched rule by `next`, and its side conditions by `side`. -/
def finishRule (next side : Scope → Expr → M Expr) (s : Scope) (unknowns : Array Expr) (proof : Expr) : M Expr := do
  for x in unknowns do
    let t ← x.mvarId!.getType
    if ← isStatement t then x.mvarId!.assign (← enter s t next)
    else if ← isProp t then x.mvarId!.assign (← side s (← instantiateMVars t))
  let proof ← instantiateMVars proof
  if proof.hasExprMVar then throwError "the goal does not determine the arguments of {proof.getAppFn}"
  s.close proof

/-- The rule `pull` for a statement, which passes to the parameters of the scope `s`, up to its last `n` arguments. -/
def Scope.pullRule (s : Scope) (statement : Expr) (n : Nat) : MetaM Expr := do
  let name := predicate statement ++ `pull
  let rule := Expr.const name ((← getConstVal name).levelParams.map fun _ => s.level)
  let (xs, _, conclusion) ← forallMetaTelescope (← inferType rule)
  assignArgs (← inferType xs[xs.size - n]!) statement
  assignArgs (conclusion.getArg! 0) s.type
  assignArgs (conclusion.getArg! (← frameIndex (predicate statement))) s.code
  instantiateMVars (mkAppN rule (xs.extract 0 (xs.size - n)))

/-- The rules with the given attribute that may apply to a goal. -/
def rulesFor (label : Name) (goal : Expr) : M (Array Name) := do
  let rules := (← read).rules
  let key := head (← subject goal)
  return rules.getD (label, predicate goal, key) #[] ++ rules.getD (label, predicate goal, .anonymous) #[]

/-- A hypothesis that matches the goal: its proof and its statement, the values of its parameters, and their code. -/
def byFact (goal : Expr) (mode : TransparencyMode) : OptionT M (Expr × Expr × Expr × Expr) := do
  let key := head (← subject goal)
  (← read).facts.firstM fun (p, k, proof, statement, pattern) => do
    guard (p == predicate goal && k == key)
    let found ← instantiateMVars (← matching goal pattern mode).2
    guard !found.hasExprMVar
    return (proof, statement, found.appFn!, found.appArg!)

/-- Proves `g` with `prove`, from the given hypotheses and the rules with the given attributes. -/
def run (labels : List Name) (hypotheses : Array Expr) (prove : Scope → Expr → M Expr) (g : MVarId) : MetaM Unit := do
  let mut rules := {}
  let mut positions : Std.HashMap Name (Nat × Nat) := {}
  for label in labels do
    for rule in ← labelled label do
      let t := (← getConstVal rule).type.getForallBody
      let .const p _ := t.getAppFn | continue
      unless positions.contains p do positions := positions.insert p (← frameIndex p, ← subjectIndex p)
      let (frame, index) := positions[p]!
      if index > 0 && (t.getArg! 0).isBVar && (t.getArg! frame).isBVar then
        rules := rules.alter (label, p, Complexity.Tactic.key p (t.getArg! index)) fun old => (old.getD #[]).push rule
  let base (t : Expr) : MetaM Expr := return (layers (t.getArg! (← frameIndex (predicate t)))).1
  let t ← Complexity.Tactic.tidy (← g.getType)
  let e ← base t
  let α ← if (← frameIndex (predicate t)) == 0 then pure e else pure (← whnf (← inferType e)).bindingDomain!
  let level ← getDecLevel α
  withLocalDeclD `a α fun a => withLocalDeclD `α (.sort level.succ) fun type => do
  withLocalDeclD `e (← mkArrow type (.const ``Complexity.Tree [])) fun code => do
    let root : Scope := { level, vars := #[a], type := α, tuple := a, code := e, tree := e.beta #[a] }
    let c : Context := { root, type, code, rules, known := ← IO.mkRef {} }
    let facts ← hypotheses.reverse.filterMapM fun h => do
      let statement ← Complexity.Tactic.tidy (← inferType h)
      unless (← getEnv).contains (predicate statement ++ `pull) do return none
      unless (← base statement) == e do return none
      ReaderT.run (r := c) <| enter root statement fun s goal => do
        return some (predicate goal, head (← subject goal), h, statement,
          ← mkLambdaFVars (s.vars.extract 1) (.app goal (.app s.tuple s.tree)))
    g.assign (← (enter root t prove).run { c with facts })

end AnyHardCode.Tactic
