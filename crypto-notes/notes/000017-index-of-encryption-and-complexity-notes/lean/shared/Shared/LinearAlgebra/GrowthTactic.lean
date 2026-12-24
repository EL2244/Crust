import Shared.LinearAlgebra.Growth.Exponential
import Shared.LinearAlgebra.Growth.Rules

/-! # The tactic `growth`

It proves inequalities "for all large `n`" and limits, by finding the leading term of the expression or, where there are
exponentials, of its logarithm. -/

open Lean Meta Elab

namespace Shared.Growth.Tactic

/-- A proof of `Leading f C a b c`. -/
structure Lead where
  (C a b c proof : Expr)
  deriving Inhabited

/-- A constant as a floating-point function of the unknowns that occur in it, which are numbered. -/
structure Formula where
  unknowns : List Nat
  eval : Array Float → Float
  deriving Inhabited

/-- A comparison `left < right`, `left ≤ right` or `left = right` of two real constants. -/
structure Condition where
  rel : Name
  (left right : Formula)

/-- The variable that tends to infinity, and the local context without it. -/
structure Context where
  n : Expr
  outer : LocalContext
  depth : Nat := 0

structure State where
  unknowns : Array Expr := #[]
  hypotheses : Option (Array (Expr × Condition)) := none
  leads : Std.HashMap Expr (Option Lead) := {}
  sides : Std.HashMap (Expr × Bool) (Option Expr) := {}
  signs : Std.HashMap Expr (Array Expr) := {}
  bounds : Std.HashMap (Expr × Bool) (Option Expr) := {}
  notes : Array MessageData := #[]

abbrev M := ReaderT Context (StateRefT State TermElabM)

def real : Expr := mkConst ``Real
def num (k : Nat) : MetaM Expr := mkNumeral real k
def isZero (e : Expr) : Bool := e.nat? == some 0
def app (f : Name) (xs : Array Expr) : M Expr := mkAppM f xs
def fn (e : Expr) : M Expr := do mkLambdaFVars #[(← read).n] e
def isConst (e : Expr) : M Bool := return !e.containsFVar (← read).n.fvarId!
def note (m : MessageData) : M Unit := do
  let m ← addMessageContext m
  modify fun s => { s with notes := s.notes.push m }

def firstOf {α : Type} : List (M α) → M α
  | [] => failure
  | x :: xs => try x catch _ => firstOf xs

def deeper {α : Type} (x : M α) : M α := do
  guard ((← read).depth < 100)
  withReader (fun c => { c with depth := c.depth + 1 }) x

/-! ## Conditions on constants and exponents

Most conditions that are tried are false or do not follow from the hypotheses. A search for a numerical counterexample
saves the work of trying to prove them. -/

/-- Runs a tactic on a new goal, and returns the term and the remaining goals. -/
def runOn (goal : Expr) (tac : Syntax) : M (Expr × List MVarId) := do
  let m ← mkFreshExprSyntheticOpaqueMVar goal
  let rest ← Term.withoutErrToSorry <| Tactic.run m.mvarId! <| Tactic.withoutRecover <| Tactic.evalTactic tac
  return (← instantiateMVars m, rest)

def prove (goal : Expr) (tac : Syntax) : M Expr := do
  let before ← getEnv
  let (p, rest) ← runOn goal (← `(tactic| first | $(⟨tac⟩):tactic | fail))
  guard (rest.isEmpty && !p.hasSyntheticSorry)
  -- Proofs are remembered across backtracking, which undoes auxiliary theorems, so these are put in line.
  let after ← getEnv
  return p.replace fun
    | .const c us => if before.contains c then none else (after.find? c).map (·.instantiateValueLevelParams! us (allowOpaque := true))
    | _ => none

/-- Whether nothing can be known of `e` except from the hypotheses. -/
def isVariable (e : Expr) : Bool := e.isFVar || e.isAppOfArity ``Exists.choose 3

def subterms (e : Expr) : Array Expr := go e #[] where
  go : Expr → Array Expr → Array Expr
    | e@(.app f x), s => if s.contains e || isVariable e then s else (go x (go f s)).push e
    | _, s => s

partial def formula (e : Expr) : M Formula := do
  let map (f : Float → Float) (x : Expr) : M Formula := do
    let x ← formula x
    return ⟨x.unknowns, fun v => f (x.eval v)⟩
  let map₂ (f : Float → Float → Float) (x y : Expr) : M Formula := do
    let (x, y) := (← formula x, ← formula y)
    return ⟨x.unknowns ∪ y.unknowns, fun v => f (x.eval v) (y.eval v)⟩
  let const (x : Float) : M Formula := return ⟨[], fun _ => x⟩
  let div (x y : Float) := if y == 0 then 0 else x / y
  match e.consumeMData.getAppFnArgs with
  | (``OfNat.ofNat, #[_, .lit (.natVal k), _]) => const (.ofNat k)
  | (``OfScientific.ofScientific, #[_, _, .lit (.natVal m), s, .lit (.natVal k)]) =>
    const (.ofScientific m (s.isConstOf ``Bool.true) k)
  | (``Nat.cast, #[_, _, x]) => formula x
  | (``HAdd.hAdd, #[_, _, _, _, x, y]) => map₂ (· + ·) x y
  | (``HSub.hSub, #[.const ``Real _, _, _, _, x, y]) => map₂ (· - ·) x y
  | (``HMul.hMul, #[_, _, _, _, x, y]) => map₂ (· * ·) x y
  | (``HDiv.hDiv, #[.const ``Real _, _, _, _, x, y]) => map₂ div x y
  | (``HPow.hPow, #[_, _, _, _, x, y]) => map₂ Float.pow x y
  | (``Max.max, #[_, _, x, y]) => map₂ max x y
  | (``Min.min, #[_, _, x, y]) => map₂ min x y
  | (``Neg.neg, #[_, _, x]) => map (-·) x
  | (``Inv.inv, #[_, _, x]) => map (div 1) x
  | (``abs, #[_, _, _, x]) => map Float.abs x
  | (``Real.exp, #[x]) => map Float.exp x
  | (``Real.log, #[x]) => map (fun x => if x == 0 then 0 else x.abs.log) x
  | _ =>
    let known := (← get).unknowns
    let i ← known.findIdxM? fun x => withNewMCtxDepth <| withReducible <| isDefEq e x
    if i.isNone then modify ({ · with unknowns := known.push e })
    let i := i.getD known.size
    return ⟨[i], (·[i]!)⟩

def condition (t : Expr) : M Condition := do
  let .app (.app rel x) y := t | failure
  return ⟨rel.getAppFn.constName, ← formula x, ← formula y⟩

def Condition.unknowns (c : Condition) : List Nat := c.left.unknowns ∪ c.right.unknowns

/-- Whether the condition holds at `v`, with no overflow or underflow. -/
def Condition.holds (c : Condition) (v : Array Float) : Bool :=
  let (x, y) := (c.left.eval v, c.right.eval v)
  x.isFinite && y.isFinite && (c.rel != ``Eq && x < y || c.rel != ``LT.lt && x == y && x != 0)

/-- The opposite of an inequality, with a margin for rounding errors. -/
def Condition.opposite (c : Condition) : Condition :=
  ⟨``LT.lt, { c.right with eval v := let y := c.right.eval v; y + 1e-7 * (1 + y.abs) }, c.left⟩

/-- Pushes casts inwards and unfolds local definitions. -/
def pushCasts (e : Expr) : M Simp.Result := do
  let context ← Simp.mkContext { zetaDelta := true } #[← NormCast.pushCastExt.getTheorems]
  let pre (e : Expr) : SimpM Simp.Step := return if e.isAppOf ``Exists.choose then .done { expr := e } else .continue
  let (r, _) ← Simp.main e context (methods := { pre, post := Simp.rewritePost })
  return { r with expr := ← instantiateMVars r.expr }

/-- The comparisons of natural or real numbers that `h` proves, as comparisons of real numbers. -/
partial def comparisons (h : Expr) : M (Array (Expr × Condition)) := do
  let t ← whnfR (← instantiateMVars (← inferType h))
  let via (rule : Name) := do comparisons (← app rule #[h])
  let (rel, args) := t.getAppFnArgs
  firstOf [match rel, args[0]? with
    | ``And, _ => return (← via ``And.left) ++ (← via ``And.right)
    | ``Not, some p => do
      let p ← whnfR p
      if p.isAppOf ``LT.lt then via ``le_of_not_gt else if p.isAppOf ``LE.le then via ``lt_of_not_ge else failure
    | ``LT.lt, some (.const ``Nat _) => via ``Nat.add_one_le_of_lt
    | ``LE.le, some (.const ``Nat _) => via ``Rules.le_of_nat
    | ``Eq, some (.const ``Nat _) => do comparisons (← mkCongrArg (← mkAppOptM ``Nat.cast #[real, none]) h)
    | ``LT.lt, some (.const ``Real _) | ``LE.le, some (.const ``Real _) | ``Eq, some (.const ``Real _) => do
      let r ← pushCasts t
      return #[(← mkExpectedTypeHint (← r.mkEqMP h) r.expr, ← condition r.expr)]
    | _, _ => failure, pure #[]]

def hypotheses : M (Array (Expr × Condition)) := do
  if let some hs := (← get).hypotheses then return hs
  let hs ← (← getLocalHyps).flatMapM comparisons
  modify ({ · with hypotheses := hs })
  return hs

/-- The hypotheses about the given unknowns and about those that at most `steps` hypotheses link to them. -/
def relevant (steps : Nat) (unknowns : List Nat) : M (Array (Expr × Condition)) := do
  let hs ← hypotheses
  let widen (xs : List Nat) := hs.foldl (fun ys (_, c) => if c.unknowns.any xs.contains then c.unknowns ∪ ys else ys) xs
  let unknowns := widen^[steps] unknowns
  return hs.filter (·.2.unknowns.all unknowns.contains)

/-- Looks for values that meet all the conditions, by changing an unknown of a violated one again and again. Natural
numbers are at least 2, and only variables are negative, so that the values agree with what `signs` may find. -/
def satisfiable (cs : Array Condition) : M Bool := do
  let unknowns := (← get).unknowns
  let isReal ← unknowns.mapM fun x => return (← whnfR (← inferType x)) == real
  let mut v : Array Float := isReal.map (if · then 0.3 else 3)
  let mut seed := 1
  for _ in [0:120] do
    let some c := cs.find? (!·.holds v) | return true
    seed := seed * 48271 % 2147483647
    let some i := c.unknowns[seed % c.unknowns.length]? | return false
    let (x, y) := (c.left.eval v, c.right.eval v)
    let a := #[x, y, 1.1 * x, 0.9 * y, 3 * x, y / 3, v[i]! * 7, v[i]! / 7, -v[i]!, 0.01, 0.7, 2, 40][seed / 64 % 13]!
    let a := if isReal[i]! then a else max a.ceil 2
    if a.abs < 1e6 && (a > 0 || isVariable unknowns[i]!) then v := v.set! i a
  return false

def isNonlinear (e : Expr) : M Bool :=
  match e.getAppFnArgs with
  | (``HMul.hMul, #[_, _, _, _, x, y]) => varies x <&&> varies y
  | (``HDiv.hDiv, #[_, _, _, _, _, y]) | (``Inv.inv, #[_, _, y]) => varies y
  | (``HPow.hPow, #[_, type, _, _, _, _]) => pure (type == real) <||> varies e
  | _ => pure false
where
  /-- Whether linear arithmetic takes `x` for more than a number. -/
  varies (x : Expr) : M Bool := do
    if (x.find? fun c => c.isConstOf ``Real.log || c.isConstOf ``Real.exp).isSome || x.hasFVar then return true
    return !(← formula x).unknowns.isEmpty

mutual

/-- Proves `x < y` or `x ≤ y` for two constants. Nonlinear reasoning is used only if `hard` is set. -/
partial def side (rel : Name) (x y : Expr) (hard := false) : M Expr := do
  if x == y then return ← if rel == ``LE.le then app ``le_refl #[x] else failure
  let goal ← app rel #[x, y]
  if let some r := (← get).sides[(goal, hard)]? then return ← r.getM
  let r ← optional <| withLCtx' (← read).outer do
    if hard then if let some h ← optional (side rel x y) then return h
    let pushed ← pushCasts goal
    let c ← condition pushed.expr
    let refuted ← satisfiable (((← relevant 4 c.unknowns).map (·.2)).push c.opposite)
    let unknowns := (← get).unknowns
    guard !(refuted && c.unknowns.all (isVariable unknowns[·]!))
    firstOf [
      do guard !hard; prove goal (← `(tactic| first | with_reducible assumption | positivity | (norm_num1; done))),
      do guard (rel == ``LT.lt && isZero y)
         match x.getAppFnArgs with
         | (``Neg.neg, #[_, _, x]) => app ``neg_neg_of_pos #[← side rel y x hard]
         | (``Inv.inv, #[_, _, x]) => app ``Rules.inv_neg_of_neg #[← side rel x y hard]
         | _ => failure,
      do guard !refuted; pushed.mkEqMPR (← arithmetic pushed.expr c.unknowns hard),
      do guard !hard; prove goal (← `(tactic| (norm_num; done)))]
  modify fun s => { s with sides := s.sides.insert (goal, hard) r }
  if r.isNone && !hard && goal.hasFVar then note m!"undecided: {goal}"
  r.getM

/-- Runs `linarith` or, if `hard` is set, `nlinarith`, with the relevant hypotheses and the signs of the subterms. -/
partial def arithmetic (goal : Expr) (unknowns : List Nat) (hard : Bool) : M Expr := do
  let terms := subterms goal
  if hard then guard (← terms.anyM isNonlinear)
  let hs := (← relevant (if hard then 1 else 4) unknowns).map (·.1)
  let casts := (subterms (mkAppN goal (← hs.mapM (inferType ·)))).filter fun e =>
    e.isAppOfArity ``Nat.cast 3 && !terms.contains e
  let mut facts := hs ++ (← (terms ++ casts).flatMapM signs)
  let logs := terms.filterMap fun e => (e.app1? ``Real.log).filter (!·.hasFVar)
  for u in logs do for v in logs do
    facts := facts ++ (← optional do
      let h ← side ``LT.lt u v
      app ``Real.log_lt_log #[← side ``LT.lt (← num 0) u, h]).toArray
  let tac ← if hard then `(tactic| first | positivity | nlinarith)
    else `(tactic| first | linarith | (simp only [max_def, min_def, abs_eq_max_neg]; split_ifs <;> linarith))
  let (types, proofs) := (((← facts.mapM (inferType ·)).zip facts).toList.eraseDupsBy (·.1 == ·.1)).toArray.unzip
  return mkAppN (← prove (← mkArrowN types goal) (← `(tactic| (clear * -; intros; $tac)))) proofs

/-- What is easily known of the sign of a term that linear arithmetic takes for an unknown. -/
partial def signs (e : Expr) : M (Array Expr) := do
  if let some r := (← get).signs[e]? then return r
  modify fun s => { s with signs := s.signs.insert e #[] }
  let lt (x y : Expr) := side ``LT.lt x y
  let r ← firstOf [do
    match e.getAppFnArgs with
    | (``Real.exp, #[x]) => return #[← app ``Real.exp_pos #[x]]
    | (``Real.log, #[x]) => return #[← firstOf [do app ``Real.log_pos #[← lt (← num 1) x],
        do app ``Real.log_neg #[← lt (← num 0) x, ← lt x (← num 1)]]]
    | (``Inv.inv, #[_, _, x]) =>
      guard (← isNonlinear e)
      let h ← lt (← num 0) x
      return #[← app ``inv_pos_of_pos #[h], ← app ``mul_inv_cancel₀ #[← app ``ne_of_gt #[h]]]
    | (``Nat.cast, #[_, _, k]) => firstOf <| [2, 1, 0].map fun j => do
      return (← comparisons (← prove (← app ``LE.le #[mkNatLit j, k]) (← `(tactic| omega)))).map (·.1)
    | _ =>
      guard (← isNonlinear e)
      firstOf <| [``LT.lt, ``LE.le].map fun rel => return #[← prove (← app rel #[← num 0, e]) (← `(tactic| positivity))],
    pure #[]]
  modify fun s => { s with signs := s.signs.insert e r }
  return r

end

def positiveConst (x : Expr) (hard := true) : M Expr := do side ``LT.lt (← num 0) x hard

def nonzeroConst (x : Expr) : M Expr := firstOf
  [do app ``ne_of_gt #[← positiveConst x], do app ``ne_of_lt #[← side ``LT.lt x (← num 0) true]]

def tidy (e : Expr) : M (Expr × Expr) := do
  if e.isFVar || e.nat?.isSome then return (e, ← mkEqRefl e)
  let rules ← [``mul_zero, ``zero_mul, ``add_zero, ``zero_add, ``mul_one, ``one_mul, ``neg_zero, ``neg_neg, ``one_pow,
    ``Real.one_rpow, ``inv_one, ``Nat.cast_ofNat, ``Nat.cast_one, ``Nat.cast_zero, ``abs_one, ``abs_zero, ``max_self,
    ``add_neg_cancel, ``neg_add_cancel, ``Real.log_one, ``Real.log_inv, ``one_div].foldlM (·.addConst ·) ({} : SimpTheorems)
  let (r, _) ← simp e (← Simp.mkContext {} #[rules])
  return (r.expr, ← r.getProof' e)

/-! ## Leading terms -/

/-- Reads a proof of `Leading f C a b c`, where `f n` is `e`, and simplifies the constants. -/
def readLead (e p : Expr) : M Lead := do
  let #[_, C, a, b, c] := (← Core.betaReduce (← instantiateMVars (← inferType p))).getAppArgs | failure
  let (C', hC) ← tidy C; let (a', ha) ← tidy a; let (b', hb) ← tidy b; let (c', hc) ← tidy c
  return ⟨C', a', b', c', mkAppN (mkConst ``Leading.cast) #[← fn e, C, C', a, b, c, a', b', c', p, hC, ha, hb, hc]⟩

inductive Comparison | below (h : Expr) | above (h : Expr) | equal (ha hb hc : Expr) | unknown

def compareLeads (x y : Lead) : M Comparison := do
  let mut equal := #[]
  for (u, v, rule) in [(x.a, y.a, ``Below.first), (x.b, y.b, ``Below.second), (x.c, y.c, ``Below.third)] do
    let same ← optional (do app ``le_antisymm #[← side ``LE.le u v, ← side ``LE.le v u])
    if let some h := same then equal := equal.push h; continue
    for hard in [false, true] do
      if let some h ← optional (side ``LT.lt u v hard) then
        return .below (mkAppN (mkConst rule) (#[x.a, x.b, x.c, y.a, y.b, y.c] ++ (← equal.mapM (app ``le_of_eq #[·])) ++ #[h]))
      if let some h ← optional (side ``LT.lt v u hard) then
        return .above (mkAppN (mkConst rule) (#[y.a, y.b, y.c, x.a, x.b, x.c] ++ (← equal.mapM (app ``Eq.ge #[·])) ++ #[h]))
    return .unknown
  return .equal equal[0]! equal[1]! equal[2]!

/-- Brings two leading terms to the same monomial. -/
def align (x y : Lead) : Comparison → M (Array Expr)
  | .below h => return #[← app ``Leading.of_below #[x.proof, h], y.proof]
  | .above h => return #[x.proof, ← app ``Leading.of_below #[y.proof, h]]
  | .equal ha hb hc => return #[← app ``Leading.cast #[x.proof, ← mkEqRefl x.C, ha, hb, hc], y.proof]
  | .unknown => failure

def shape (e : Expr) : Expr × Option Expr :=
  (e.getAppFn, if e.isAppOf ``Nat.cast || e.isAppOf ``Int.cast then some e.appArg!.getAppFn else none)

/-- Instantiates the relation `h` so that `e` is its right side (if `right`), or else its left side, possibly inside an
absolute value. Returns the other side and the proof. An inequality of natural numbers is cast to the reals. -/
def instance? (e h : Expr) (right := false) : M (Expr × Expr) := withNewMCtxDepth do
  let (xs, _, t) ← forallMetaTelescope (← instantiateMVars (← inferType h))
  let mut p := mkAppN h xs
  if t.isAppOfArity ``LE.le 4 && t.getArg! 0 == mkConst ``Nat then
    p := mkAppN (mkConst ``Rules.le_of_nat) #[t.getArg! 2, t.getArg! 3, p]
  let .app (.app _ l) r := (← inferType p).consumeMData | failure
  let l := if l.isAppOf ``abs && !right then l.appArg! else l
  let (here, there) := if right then (r, l) else (l, r)
  let (here, there) := if here.isAppOfArity ``HSub.hSub 6 && t.isAppOf ``LE.le && h.isConst
    then (here.getArg! 4, here.getArg! 5) else (here, there)
  guard (shape here == shape e && (← withReducibleAndInstances (isDefEq here e)))
  p ← instantiateMVars p
  guard !p.hasExprMVar
  return (← instantiateMVars there, p)

def byRules (rules : List Name) (e : Expr) : M (Expr × Expr) := firstOf <| rules.map fun r => do
  let (g, p) ← instance? e (mkConst r)
  return (g, ← fn p)

open Rules in
def rewriting := byRules [``real_sub, ``real_div, ``real_logb, ``real_sqrt, ``real_pow, ``real_zpow, ``real_min, ``nat_add,
  ``nat_succ, ``nat_mul, ``nat_pow, ``nat_max, ``nat_min, ``nat_sub, ``nat_log2, ``int_nat, ``int_neg, ``int_add, ``int_sub, ``int_mul]

/-- States the proof `p` as `rel f g`. -/
def stateAs (rel : Name) (f g p : Expr) : M Expr := do mkExpectedTypeHint p (mkApp2 (mkConst rel) (← fn f) (← fn g))

open Rules in
def rounding (e : Expr) : M (Expr × Expr) := do
  let (g, p) ← byRules [``round_floor, ``round_ceil, ``round_div, ``round_sqrt, ``round_log, ``round_clog,
    ``round_int_floor, ``round_int_ceil] e
  return (g, ← stateAs ``Rounded e g p)

/-- Unfolds a parameter that was introduced by a definition or by `let`. -/
def unfolding (e : Expr) : M (Expr × Expr) := do
  let inner := if e.isAppOf ``Nat.cast then e.appArg! else e
  let body ← match inner.getAppFn with
    | .fvar f => pure ((← (← f.getValue?).getM).beta inner.getAppArgs)
    | .const c _ => do
      guard !([`Nat, `Real, `Int, `Finset, `Fintype, `Classical, `Exists, `abs, `ite].contains c.getRoot)
      guard !((← getProjectionFnInfo? c).any (·.fromClass))
      whnfCore (← (← unfoldDefinition? inner).getM)
    | _ => failure
  let body ← instantiateMVars body
  let g := if e.isAppOf ``Nat.cast then mkApp e.appFn! body else body
  return (g, ← fn (← mkEqRefl e))

/-- Tries `k` on each one-sided bound for `e` among the rules and the hypotheses. -/
def withBound {α : Type} (e : Expr) (lower : Bool) (k : Expr → Expr → M α) : M α := do
  let pointwise (h : Expr) : M (Expr × Expr) := do
    let t := (← instantiateMVars (← inferType h)).getForallBody.consumeMData
    guard (t.isAppOfArity ``LE.le 4)
    let (g, p) ← instance? e h lower
    if lower || (t.getArg! 2).isAppOf ``abs then return (g, p) else return (g, ← app ``Rules.abs_of_real #[p])
  let use (g p : Expr) : M α := do k g (← if lower then stateAs ``AtMost g e p else stateAs ``AbsAtMost e g p)
  let rules := open Rules in if lower then [``lower_factorial] else
    [``upper_sub, ``upper_div, ``upper_mod, ``upper_min_left, ``upper_min_right, ``upper_choose, ``upper_factorial]
  let hyps := (← read).outer.foldl (fun s d => if d.isImplementationDetail then s else d.toExpr :: s) []
  firstOf <| (hyps ++ rules.map mkConst).map fun h => do
    let t := (← instantiateMVars (← inferType h)).consumeMData
    if t.isAppOfArity ``Filter.Eventually 3 then
      withLocalDeclD `h ((t.getArg! 1).beta #[(← read).n]) fun hn => do
        let (g, p) ← pointwise hn
        use g (← app ``Filter.Eventually.mono #[h, ← mkLambdaFVars #[(← read).n, hn] p])
    else
      let h ← if [``PolyBounded, ``PolylogBounded, ``QuasiPolyBounded].any t.isAppOf then do
          let h ← app ``Exists.choose_spec #[h]
          mkExpectedTypeHint h (← Core.betaReduce (← inferType h))
        else pure h
      let (g, p) ← pointwise h
      use g (← app ``always #[← fn p])

/-- Replaces `e` by an equal expression. The first arguments of `rule` are the two functions. -/
def viaEq (rule : Name) (e : Expr) (step : Expr → M (Expr × Expr)) (k : Expr → M Expr) : M Expr := do
  let (g, h) ← step e
  let p ← k g
  let rest := (← instantiateMVars (← inferType p)).getAppArgs.extract 1
  return mkAppN (mkConst rule) (#[← fn e, ← fn g] ++ rest ++ #[h, p])

/-- The exponent `u n` in a proof of `ExpUpper f u` or `ExpLower f u`. -/
def exponent (p : Expr) : M Expr := do
  Core.betaReduce (mkApp (← instantiateMVars (← inferType p)).appArg! (← read).n)

def cachedBound (e : Expr) (lower : Bool) (k : M Expr) : M Expr := do
  if let some r := (← get).bounds[(e, lower)]? then return ← r.getM
  modify fun s => { s with bounds := s.bounds.insert (e, lower) none }
  let p ← deeper k
  let p ← stateAs (if lower then ``ExpLower else ``ExpUpper) e (← exponent p) p
  modify fun s => { s with bounds := s.bounds.insert (e, lower) p }
  return p

mutual

partial def lead (e : Expr) : M Lead := do
  if let some r := (← get).leads[e]? then return ← r.getM
  modify fun s => { s with leads := s.leads.insert e none }
  let r ← readLead e <| ← deeper <| firstOf [leadByShape e.consumeMData.headBeta,
    viaEq ``Leading.of_eq e rewriting leadProof,
    do
      let (g, h) ← rounding e
      let error ← readLead (← mkSub e g) (← app ``Leading.rounding_error #[h])
      mkAppOptM ``Leading.of_error #[← fn e, ← fn g, none, none, none, none, ← leadOfSum error (← lead g)],
    withBound e false fun g h => do app ``Leading.squeeze #[h, ← leadProof g],
    viaEq ``Leading.of_eq e unfolding leadProof]
  modify fun s => { s with leads := s.leads.insert e r }
  return r

partial def leadProof (e : Expr) : M Expr := return (← lead e).proof

partial def leadOfSum (x y : Lead) : M Expr := firstOf [
  do app ``Leading.add (← align x y (← compareLeads x y)),
  do guard (x.b == y.b && x.c == y.c)
     app ``Exists.choose_spec #[← app ``Leading.add_of_pos #[x.proof, y.proof, ← positiveConst x.C false, ← positiveConst y.C false]],
  do app ``Exists.choose_spec #[← app ``Leading.add_incomparable #[x.proof, y.proof]]]

/-- The leading term of `x` or, if `x` is exponentially small, a bound relative to `y`. -/
partial def leadBeside (x y : Expr) : M Lead := firstOf [lead x, do
  let l ← lead y
  readLead x (← mkAppOptM ``Leading.of_div
    #[← fn x, ← fn y, none, none, none, none, ← tendsToZero (← app ``HDiv.hDiv #[x, y]), l.proof, ← nonzeroConst l.C])]

partial def leadByShape (e : Expr) : M Expr := do
  if ← isConst e then return ← app ``Leading.const #[e]
  match e.getAppFnArgs with
  | (``Nat.cast, #[_, _, k]) => guard (k == (← read).n); return mkConst ``Leading.self
  | (``HAdd.hAdd, #[_, _, _, _, x, y]) => leadOfSum (← leadBeside x y) (← leadBeside y x)
  | (``HMul.hMul, #[_, _, _, _, x, y]) => app ``Leading.mul #[← leadProof x, ← leadProof y]
  | (``Neg.neg, #[_, _, x]) => app ``Leading.neg #[← leadProof x]
  | (``abs, _) => app ``Leading.abs #[← leadProof e.appArg!]
  | (``Inv.inv, #[_, _, x]) => let l ← lead x; app ``Leading.inv #[l.proof, ← nonzeroConst l.C]
  | (``HPow.hPow, #[_, type, _, _, x, r]) =>
    guard (← isConst r)
    let l ← lead x
    if type.isConstOf ``Nat then return ← app ``Leading.pow #[l.proof, r]
    guard (type == real)
    firstOf [do app ``Leading.rpow #[l.proof, ← positiveConst l.C, r], do
      let p ← if isZero l.C then pure l.proof else app ``Leading.to_zero #[l.proof]
      app ``Leading.rpow_zero #[p, ← positiveConst r]]
  | (``Max.max, #[_, _, x, y]) =>
    let (x, y) := (← lead x, ← lead y)
    let order ← compareLeads x y
    let smaller (x y : Lead) h := do app ``Leading.max_of_neg #[x.proof, y.proof, h, ← side ``LT.lt y.C (← num 0) true]
    firstOf [match order with
        | .below h => smaller x y h
        | .above h => do app ``Leading.max_symm #[← smaller y x h]
        | _ => failure,
      do
        let l ← readLead e (← app ``Leading.max (← align x y order))
        let (``Max.max, #[_, _, u, v]) := l.C.getAppFnArgs | return l.proof
        let h ← firstOf [do app ``max_eq_left #[← side ``LE.le v u], do app ``max_eq_right #[← side ``LE.le u v], mkEqRefl l.C]
        app ``Leading.cast #[l.proof, h, ← mkEqRefl l.a, ← mkEqRefl l.b, ← mkEqRefl l.c],
      do app ``Exists.choose_spec #[← app ``Leading.max_incomparable #[x.proof, y.proof]]]
  | (``Real.log, #[x]) => firstOf [
    do
      let l ← lead x
      let rule := if !isZero l.a then ``Leading.log_of_power
        else if isZero l.b && isZero l.c then ``Leading.log_of_const else ``Leading.log_of_polylog
      firstOf [do
        guard (rule == ``Leading.log_of_const && l.C.nat? == some 1)
        let d ← readLead (← mkSub x (← num 1)) (← viaEq ``Leading.of_eq (← mkSub x (← num 1)) cancelling leadProof)
        let .below h ← compareLeads d (← lead (← num 1)) | failure
        app ``Leading.log_near_one #[← fn x, d.proof, h],
        do app rule #[l.proof, ← nonzeroConst l.C]],
    do
      let h ← if x.isAppOf ``Nat.cast then app ``ExpUpper.abs_log_nat #[← fn x.appArg!, ← expUpper x]
        else app ``ExpUpper.abs_log #[← expUpper x, ← expLower x]
      app ``Leading.squeeze #[h, ← leadProof (← exponent h)]]
  | _ => failure

/-- Multiplies out, so that equal terms cancel. -/
partial def cancelling (e : Expr) : M (Expr × Expr) := do
  let g ← withLocalDeclD `P (← mkArrow real (mkSort .zero)) fun P => do
    let (_, [goal]) ← runOn (mkApp P e) (← `(tactic| ((try push_cast); ring_nf))) | failure
    return (← instantiateMVars (← goal.getType)).consumeMData.appArg!
  return (g, ← fn (← prove (← mkEq e g) (← `(tactic| ((try push_cast); first | ring1 | (ring_nf; done))))))

partial def expUpper (e : Expr) : M Expr := cachedBound e false <| firstOf [
  do
    if ← isConst e then return ← app ``ExpUpper.log #[← fn e]
    match e.getAppFnArgs with
    | (``Real.exp, #[x]) => app ``ExpUpper.exp #[← fn x]
    | (``HMul.hMul, #[_, _, _, _, x, y]) => app ``ExpUpper.mul #[← expUpper x, ← expUpper y]
    | (``Neg.neg, #[_, _, x]) => app ``ExpUpper.neg #[← expUpper x]
    | (``abs, _) => app ``ExpUpper.abs #[← expUpper e.appArg!]
    | (``Inv.inv, #[_, _, x]) => app ``ExpUpper.inv #[← expLower x]
    | (``HPow.hPow, #[_, .const ``Real _, _, _, x, y]) => firstOf [
      do unless ← isConst x do discard (nonzeroConst (← lead x).C)
         app ``ExpUpper.rpow_log #[← fn x, ← fn y],
      do app ``ExpUpper.rpow #[← expUpper x, ← nonneg y]]
    | (``HPow.hPow, _) | (``HDiv.hDiv, _) | (``Nat.cast, _) => viaEq ``ExpUpper.of_eq e rewriting expUpper
    | _ => failure,
  do discard (nonzeroConst (← lead e).C); app ``ExpUpper.log #[← fn e],
  do match e.getAppFnArgs with
    | (``HAdd.hAdd, #[_, _, _, _, x, y]) => app ``ExpUpper.add #[← expUpper x, ← expUpper y]
    | (``Max.max, #[_, _, x, y]) => app ``ExpUpper.max #[← expUpper x, ← expUpper y]
    | _ => viaEq ``ExpUpper.of_eq e rewriting expUpper,
  do let h ← app ``Rounded.upper #[(← rounding e).2]; app ``ExpUpper.squeeze #[h, ← expUpper (← exponent h)],
  withBound e false fun g h => do app ``ExpUpper.squeeze #[h, ← expUpper g],
  viaEq ``ExpUpper.of_eq e unfolding expUpper,
  do app ``ExpUpper.of_leading #[← leadProof e],
  do note m!"no upper bound for {e}"; failure]

partial def expLower (e : Expr) : M Expr := cachedBound e true <| firstOf [
  do
    guard !(← isConst e)
    match e.getAppFnArgs with
    | (``Real.exp, #[x]) => app ``ExpLower.exp #[← fn x]
    | (``HMul.hMul, #[_, _, _, _, x, y]) => app ``ExpLower.mul #[← expLower x, ← expLower y]
    | (``Inv.inv, #[_, _, x]) => app ``ExpLower.inv #[← expUpper x, ← app ``ExpLower.positive #[← expLower x]]
    | (``HPow.hPow, #[_, .const ``Real _, _, _, x, y]) => firstOf [
      do app ``ExpLower.rpow_log #[← positive x, ← fn y], do app ``ExpLower.rpow #[← expLower x, ← nonneg y]]
    | (``HPow.hPow, _) | (``HDiv.hDiv, _) | (``Nat.cast, _) => viaEq ``ExpLower.of_eq e rewriting expLower
    | _ => failure,
  do app ``ExpLower.log #[← positive e],
  do
    let best (p q : M Expr) : M Expr := firstOf [do app ``ExpLower.sup #[← p, ← q], p, q]
    match e.getAppFnArgs with
    | (``HAdd.hAdd, #[_, _, _, _, x, y]) =>
      let part (x y : Expr) := do
        let p ← expLower x
        firstOf [do app ``ExpLower.add_left #[p, ← nonneg y],
          do mkAppOptM ``ExpLower.add_small #[← fn x, ← fn y, none, p, ← tendsToZero (← app ``HDiv.hDiv #[y, x])]]
      best (part x y) (do app ``ExpLower.add_symm #[← fn x, ← fn y, ← part y x])
    | (``Max.max, #[_, _, x, y]) =>
      best (do app ``ExpLower.max_left #[← expLower x, ← fn y]) (do app ``ExpLower.max_right #[← expLower y, ← fn x])
    | (``Min.min, #[_, _, x, y]) => app ``ExpLower.min #[← expLower x, ← expLower y]
    | _ => viaEq ``ExpLower.of_eq e rewriting expLower,
  do
    let (g, h) ← rounding e
    app ``ExpLower.mono #[← app ``Rounded.lower #[h], ← expLower (← mkSub g (← num 1))],
  withBound e true fun g h => do app ``ExpLower.mono #[h, ← expLower g],
  do
    guard (e.isAppOfArity ``Real.log 1)
    let h ← expLower e.appArg!
    app ``ExpLower.mono #[← app ``ExpLower.le_log #[h], ← expLower (← exponent h)],
  viaEq ``ExpLower.of_eq e unfolding expLower,
  do note m!"no positive lower bound for {e}"; failure]

partial def positive (e : Expr) : M Expr := do
  let l ← lead e
  app ``Leading.positive #[l.proof, ← positiveConst l.C]

partial def nonneg (e : Expr) : M Expr := firstOf [
  do stateAs ``AtMost (← num 0) e (← app ``always #[← fn (← prove (← app ``LE.le #[← num 0, e]) (← `(tactic| positivity)))]),
  do app ``Positive.nonneg #[← app ``ExpLower.positive #[← expLower e]]]

partial def tendsToTopByLead (e : Expr) : M Expr :=
  let finish (l : Lead) := do
    let .above h ← compareLeads l (← lead (← num 1)) | failure
    app ``Leading.tendsto_top #[l.proof, ← positiveConst l.C, h]
  firstOf [do finish (← lead e), do finish (← readLead e (← viaEq ``Leading.of_eq e cancelling leadProof))]

partial def tendsToZero (e : Expr) : M Expr := firstOf [
  do let l ← limit e; guard (isZero l.C); app ``Leading.tendsto #[l.proof, ← mkEqRefl l.C],
  do let h ← expUpper e; app ``ExpUpper.tendsto_zero #[h, ← tendsToTopByLead (← app ``Neg.neg #[← exponent h])]]

/-- The leading term with respect to the monomial `1`. -/
partial def limit (e : Expr) : M Lead := do
  let (l, one) := (← lead e, ← lead (← num 1))
  let order ← compareLeads l one
  if order matches .above _ then failure
  readLead e (← align l one order)[0]!

end

/-! ## Goals -/

def describe (e : Expr) : M Unit := do
  let l ← lead e
  note m!"{e} has the leading coefficient {l.C}, and the exponents {l.a}, {l.b}, {l.c} of n, log n, log log n"

/-- Proves that `g - f` is positive for all large `n`. -/
partial def less (f g : Expr) (logs := 2) : M Expr := do
  let d ← mkSub g f
  let p ← firstOf [do describe d; positive d, viaEq ``Positive.of_eq d cancelling positive,
    do
      guard (logs > 0)
      let (p, q) := (← expUpper f, ← expLower g)
      app ``ExpUpper.lt #[p, q, ← less (← exponent p) (← exponent q) (logs - 1)],
    do
      guard (logs == 2)
      let f ← if f.isAppOf ``Nat.cast then Prod.fst <$> rewriting f else pure f
      let (``HAdd.hAdd, #[_, _, _, _, x, y]) := f.getAppFnArgs | failure
      let half ← app ``HDiv.hDiv #[g, ← num 2]
      let d' ← mkSub g f
      viaEq ``Positive.of_eq d (fun _ => do return (d', ← fn (← prove (← mkEq d d') (← `(tactic| simp only [Nat.cast_add])))))
        fun _ => do app ``Positive.add_lt #[← fn x, ← fn y, ← fn g, ← less x half, ← less y half]]
  mkExpectedTypeHint p (mkApp (mkConst ``Positive) (← fn d))

def toReal (e : Expr) : M Expr := do
  if (← whnfR (← inferType e)).isConstOf ``Nat then mkAppOptM ``Nat.cast #[real, none, e] else return e

partial def eventually (p : Expr) : M Expr := do
  let inequality (type f g : Expr) (strict : Bool) := do
    let rule := if type == real then (if strict then ``Positive.lt else ``Positive.le)
      else if strict then ``Positive.nat_lt else ``Positive.nat_le
    return mkApp3 (mkConst rule) (← fn f) (← fn g) (← less (← toReal f) (← toReal g))
  match p.getAppFnArgs with
  | (``And, #[p, q]) =>
    let h ← eventually p
    modify ({ · with notes := #[] })
    app ``Filter.Eventually.and #[h, ← eventually q]
  | (``LE.le, #[t, _, f, g]) | (``GE.ge, #[t, _, g, f]) => inequality t f g false
  | (``LT.lt, #[t, _, f, g]) | (``GT.gt, #[t, _, g, f]) => inequality t f g true
  | _ => note m!"not an inequality: {p}"; failure

def solve (goal : Expr) : M Expr := do
  let body (f : Expr) : M Expr := do
    Core.transform (← Core.betaReduce (mkApp f (← read).n)) (post := fun e => return .done e.consumeMData)
  match goal.getAppFnArgs with
  | (``Filter.Eventually, #[_, p, _]) => eventually (← body p)
  | (``Filter.Tendsto, #[_, type, f, _, l]) =>
    let e ← toReal (← body f)
    discard (optional (describe e))
    if l.isAppOf ``Filter.atTop then
      let p ← firstOf [tendsToTopByLead e,
        do let h ← expLower e; app ``ExpLower.tendsto_top #[h, ← tendsToTopByLead (← exponent h)]]
      if type == real then return p else return mkApp2 (mkConst ``tendsto_nat) f p
    if isZero l.appArg! then return ← tendsToZero e
    let r ← limit e
    app ``Leading.tendsto #[r.proof, ← app ``le_antisymm #[← side ``LE.le r.C l.appArg! true, ← side ``LE.le l.appArg! r.C true]]
  | (rel, args) =>
    unless rel == ``Asymptotics.IsLittleO || rel == ``Asymptotics.IsBigO do note m!"not a goal of this tactic"; failure
    let (f, g) := (← body args[args.size - 2]!, ← body args.back!)
    let (h, q) := (← app ``ExpLower.positive #[← expLower g], ← app ``HDiv.hDiv #[f, g])
    if rel == ``Asymptotics.IsLittleO then return ← app ``Positive.isLittleO #[h, ← fn f, ← tendsToZero q]
    app ``Positive.isBigO #[h, ← fn f,
      ← firstOf [do let r ← limit q; app ``Leading.tendsto #[r.proof, ← mkEqRefl r.C], tendsToZero q]]

/-- `growth` proves `∀ᶠ n : ℕ in atTop, f n ≤ g n` (also with `<`, and conjunctions), `∃ N, ∀ n ≥ N, f n ≤ g n`,
`Tendsto f atTop atTop`, `Tendsto f atTop (𝓝 c)`, `f =o[atTop] g` and `f =O[atTop] g`, for expressions with natural or real
values that are made of arithmetic, powers, roots, `exp`, logarithms, `max`, `min`, floors and ceilings.

Constants and exponents may be variables; what is needed about them is taken from the hypotheses. An unknown function
`p` may occur if a hypothesis bounds it: `PolyBounded p`, `PolylogBounded p`, `QuasiPolyBounded p`, or, for all `n` or all
large `n`, `p n ≤ …` (for a real function, `|p n| ≤ …`) or `… ≤ p n`. -/
elab "growth" : tactic => do
  if (← whnfR (← Elab.Tactic.getMainTarget)).isAppOf ``Exists then
    Elab.Tactic.evalTactic (← `(tactic| refine Filter.eventually_atTop.1 ?_))
  let goal ← Elab.Tactic.getMainGoal
  goal.withContext do
    let target := (← instantiateMVars (← goal.getType)).cleanupAnnotations
    let outer ← getLCtx
    let (p, s) ← withLocalDeclD `n (mkConst ``Nat) fun n => (optional (solve target) { n, outer }).run {}
    let some p := p | throwError "growth failed.{MessageData.joinSep (s.notes.toList.take 12 |>.map indentD) ""}"
    unless ← isDefEq (← inferType p) target do throwError "growth: the variable must be a natural number that tends to infinity"
    goal.assign p

end Shared.Growth.Tactic
