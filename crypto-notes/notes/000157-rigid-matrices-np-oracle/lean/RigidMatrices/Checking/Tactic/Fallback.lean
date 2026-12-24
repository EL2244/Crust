import RigidMatrices.Checking.Tactic.Apply

/-!
# The tactic `checkable`: when no rule applies

Each step here turns the goal `t` into others, or returns `none`. The subject of `t` has the form `fun γ => body`.
Nothing here has to be trusted.
-/

namespace RigidMatrices.Tactic

open Lean Meta

variable (prove : Expr → SearchM Expr) (shape : Shape) (t : Expr)

/-- The body of the subject, with a loose bound variable. -/
def bodyOf : Expr := (t.getArg! shape.subject).bindingBody!

/-- Runs `k` on a new variable `γ` and the value of the subject at `γ`. -/
def inside {α : Type} (k : Expr → Expr → SearchM α) : SearchM α :=
  withLocalDeclD `γ (t.getArg! 0) fun x => k x ((bodyOf shape t).instantiate1 x)

/-- If the head of the body is a field of a structure: the number of arguments up to and including the structure. -/
def fieldArity? : SearchM (Option Nat) := do
  let projection ← getProjectionFnInfo? (bodyOf shape t).getAppFn.constName
  return (projection.filter (!·.fromClass)).map (·.numParams + 1)

/-- The numbers of arguments with which the head of the body is declared, or occurs in a rule. -/
def arities : SearchM (List Nat) := do
  let declared ← match ← fieldArity? shape t, (bodyOf shape t).getAppFn with
    | some arity, _ => pure [arity]
    | _, .const c _ => pure [(← getConstInfo c).type.getNumHeadForalls]
    | _, .bvar _ => pure [0]
    | _, _ => pure []
  return declared ++ (← rulesFor shape.name (bodyOf shape t)).map (·.arity)

/-- A size is replaced by a bound. -/
def byBound : SearchM (Option Expr) := do
  unless shape.size do return none
  (← rulesFor ``LE.le (bodyOf shape t)).findSomeM? fun r => attempt do
    let (bound, le) ← inside shape t fun x b => do
      let (bound, le) ← r.matchLeft b
      return (← mkLambdaFVars #[x] bound, ← mkLambdaFVars #[x] le)
    let larger := setArg t shape.subject bound
    let h ← completely (prove larger)
    mkAppM (shape.name ++ `of_le) #[← mkExpectedTypeHint h (← instantiateMVars larger), t.getArg! shape.subject, le]

/-- An array is read at an index. -/
def byIndexing : SearchM (Option Expr) := do
  let body := bodyOf shape t
  let .app array index := body | return none
  unless shape.name == ``Reads && array.hasLooseBVars do return none
  unless (← arities shape t).any (· < body.getAppNumArgs) do return none
  useNamed prove shape t `app (#[array, index].map (.lam `γ (t.getArg! 0) · .default))

/-- The head is rewritten or unfolded. -/
def byRewriting : SearchM (Option Expr) := do
  let rewritten ← inside shape t fun x b => do
    let some (b', eq) ← rewriteHead? b !shape.isGuard | return none
    return some (← mkLambdaFVars #[x] b', ← eq.mapM fun eq => do mkFunExt (← mkLambdaFVars #[x] eq))
  let some (f, eq) := rewritten | return none
  let t' := setArg t shape.subject f
  let h ← prove t'
  let some eq := eq | return h
  return mkApp4 (.const ``Eq.mpr [.zero]) t t' (← mkCongrArg t.appFn! eq) h

/-- A field of a structure is read from the tuple of its fields. -/
def byField : SearchM (Option Expr) := do
  unless shape.name == ``Reads && (← fieldArity? shape t) == some (bodyOf shape t).getAppNumArgs do return none
  let viewed ← inside shape t fun x b => do
    let some φ ← fields? (← inferType b.appArg!) | return none
    let tuple ← whnfCore (φ.beta #[b.appArg!])
    (← select? b tuple (← mkAppM `RigidMatrices.Data.view #[φ, b.appArg!])).mapM (mkLambdaFVars #[x] ·)
  viewed.mapM fun f => prove (setArg t shape.subject f)

/-- A structure is built, or guessed, as the tuple of its fields. -/
def byTuple : SearchM (Option Expr) := do
  let built := shape.name == ``Reads &&
    ((← getEnv).find? (bodyOf shape t).getAppFn.constName).any (· matches .ctorInfo _)
  unless built || shape.name == ``Guessable do return none
  let φ ← inside shape t fun x b => do
    (← fields? (← if built then inferType b else pure b)).mapM (mkLambdaFVars #[x] ·)
  φ.bindM fun φ => useNamed prove shape t `comap #[φ]

/-- An argument from a fixed finite type is replaced by each of its values. -/
def byCases : SearchM (Option Expr) := do
  if shape.isGuard then return none
  let split ← inside shape t fun x b => do
    let args := ((← matchMatcherApp? b).map (·.discrs)).getD b.getAppArgs
    for a in args.reverse.filter (·.containsFVar x.fvarId!) do
      let type ← inferType a
      if a == x || type.containsFVar x.fvarId! || !(← whnf (← inferType type)).isType0 then continue
      if (← synthInstance? (← mkAppM ``Finite #[type])).isNone then continue
      let motive ← withLocalDeclD `k type fun k => do mkLambdaFVars #[k, x] ((← kabstract b a).instantiate1 k)
      if ← isTypeCorrect motive then return some #[motive, ← mkLambdaFVars #[x] a]
    return none
  split.bindM fun given => useNamed prove shape t `cases given

/-- A `match` on a variable that is not part of the input is split. -/
def byMatch : SearchM (Option Expr) := do
  if shape.isGuard then return none
  let some matcher ← inside shape t fun _ b => matchMatcherApp? b | return none
  let some k := matcher.discrs.find? (·.fvarId?.any (bodyOf shape t).containsFVar) | return none
  attempt do
    let g ← mkFreshExprSyntheticOpaqueMVar t
    for case in ← g.mvarId!.cases k.fvarId! do
      case.mvarId.withContext do case.mvarId.assign (← prove (← case.mvarId.getType))
    return g

/-- A function that is given by name is tabulated. -/
def byTabulating : SearchM (Option Expr) := do
  let body := bodyOf shape t
  if shape.name != ``Reads || body.isLambda then return none
  if body.hasLooseBVars && (← arities shape t).all (· ≤ body.getAppNumArgs) then return none
  let f ← inside shape t fun x b => do
    forallBoundedTelescope (← inferType b) (some 1) fun ys _ => mkLambdaFVars (#[x] ++ ys) (mkAppN b ys)
  unless f.bindingBody!.isLambda do return none
  some <$> prove (setArg t shape.subject f)

/-- A size is compared with its budget. -/
def byComparing : SearchM (Option Expr) :=
  let rules := match shape.name with
    | ``AtMost => [`refl, `of_exponent, `of_logarithmic, `of_arithmetic]
    | ``Logarithmic => [`of_arithmetic]
    | _ => []
  rules.findSomeM? fun c => useNamed prove shape t c

/-- The steps, in the order in which they are tried. -/
def fallback : SearchM (Option Expr) :=
  [byBound, byIndexing, byRewriting, byField, byTuple, byCases, byMatch, byTabulating, byComparing].findSomeM?
    fun step => step prove shape t

end RigidMatrices.Tactic
