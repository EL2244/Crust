import SailX86.Bits
/-!
# sail_run: symbolic execution of Sail's functions

`sail_run [simp lemmas] using [rules] until [functions]` works on a goal `WP m σ Q E` or `WPE m σ Q R E`.  It stops at the end of the program, at a function of
`until`, or at a condition that it cannot decide; `sail_run!` splits on such a condition.  Side conditions go to `sail_side` and stay if it fails.
-/
namespace SailX86
open Lean Meta Elab Tactic Sail X86

theorem WP.pure' {α : Type} {σ : St} {Q : α → St → Prop} {E} {a : α} (q : Q a σ) : WP (Pure.pure a : SailM α) σ Q E := q
theorem WPE.pure' {ρ α : Type} {σ : St} {Q : α → St → Prop} {R E} {a : α} (q : Q a σ) : WPE (Pure.pure a : SailME ρ α) σ Q R E := q
set_option allowUnsafeReducibility true in
attribute [irreducible] WP WPE
theorem not_of_eq_false' (p : Prop) (h : p = False) : ¬ p := h ▸ id
theorem WP.ite_split' {c c' : Prop} [Decidable c] {x y : SailM α} (h : c = c') (p : c' → WP x σ Q E) (q : ¬ c' → WP y σ Q E) : WP (ite c x y) σ Q E :=
  WP.ite_split (h ▸ p) (h ▸ q)
theorem WPE.ite_split' {c c' : Prop} [Decidable c] {x y : SailME ρ α} (h : c = c') (p : c' → WPE x σ Q R E) (q : ¬ c' → WPE y σ Q R E) : WPE (ite c x y) σ Q R E :=
  WPE.ite_split (h ▸ p) (h ▸ q)

syntax "sail_side" : tactic
macro_rules | `(tactic| sail_side) => `(tactic| (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega))
macro_rules | `(tactic| sail_side) => `(tactic| omega)
macro_rules | `(tactic| sail_side) => `(tactic| with_reducible assumption)

structure Run where
  ctx : Simp.Context
  procs : Simp.SimprocsArray
  rules : Array Expr
  stop : Array Name
  split : Bool
  trace : Bool

/-- The value of a closed term of Sail's, by the kernel. -/
def ground? (e : Expr) : MetaM (Option Expr) := do
  if e.hasFVar || e.hasMVar || e.hasLooseBVars then return none
  let some f := e.getAppFn.constName? | return none
  unless (`X86.Functions).isPrefixOf f || (`Sail).isPrefixOf f || f == ``BEq.beq || f == ``Decidable.decide || f == ``Int.toNat || f == ``Int.ediv ||
    f == ``HPow.hPow || f == ``Min.min || f == ``Nat.mod || f == ``Int.tdiv do return none
  if f == ``BEq.beq && (e.getAppNumArgs != 4 || (e.getArg! 0).isConstOf ``String) then return none
  let t ← whnfR (← inferType e)
  let env ← getEnv
  let k (x : Expr) : Option Expr := match Kernel.whnf env {} x with | .ok v => some v | _ => none
  if t.isConstOf ``Nat then return (← evalNat? e).map toExpr
  if t.isConstOf ``Int then
    let some v := k e | return none
    let some n ← evalNat? v.appArg! | return none
    return some (toExpr (if v.isAppOf ``Int.ofNat then Int.ofNat n else Int.negSucc n))
  if t.isAppOfArity ``BitVec 1 then
    let some w ← evalNat? t.appArg! | return none
    let some n ← evalNat? (mkApp2 (mkConst ``BitVec.toNat) t.appArg! e) | return none
    return some (toExpr (BitVec.ofNat w n))
  let some c := t.constName? | return none
  unless ← isEnumType c do return none
  let some v := k e | return none
  return if v.isConst && v != e then some v else none

def Run.simp (c : Run) (e : Expr) : MetaM Simp.Result := do
  if e.isLit then return { expr := e }
  let ms := Simp.mkDefaultMethodsCore c.procs
  let pre : Simp.Simproc := fun e => do
    if let some v ← ground? e then return .done { expr := v } else ms.pre e
  let dpre : Simp.DSimproc := fun e => do
    if let some v ← ground? e then return .done v else ms.dpre e
  let discharge? : Simp.Discharge := fun e => do
    if let some p ← ms.discharge? e then return some p
    let g ← mkFreshExprMVar e
    try
      let some g' ← g.mvarId!.falseOrByContra | return some (← instantiateMVars g)
      g'.withContext do Omega.omega (← getLocalHyps).toList g' {}
      return some (← instantiateMVars g)
    catch _ => return none
  return (← Simp.main e c.ctx (methods := { ms with pre, dpre, discharge? })).1

def side (g : MVarId) : TacticM Bool := do
  let s ← saveState
  try
    let r ← withoutRecover <| Tactic.run g (evalTactic (← `(tactic| sail_side)))
    if r.isEmpty then return true else s.restore; return false
  catch _ => s.restore; return false

/-- A proof of P σ for an invariant P: from a hypothesis, or by the lemma P.u (P.u_R for a register R, if there is one) for a state u σ' .. -/
partial def inv (c : Run) (P σ : Expr) : TacticM (Option Expr) := do
  let want := mkApp P σ
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if t.isApp && t.appArg! == σ then
      if t.getAppFn == P.getAppFn then if ← withReducible (isDefEq t want) then return d.toExpr
      if let (some a, some b) := (t.getAppFn.constName?, P.getAppFn.constName?) then
        let n := a ++ .mkSimple ("to" ++ b.getString!)
        if (← getEnv).contains n then return ← mkAppM n #[d.toExpr]
  let some u := σ.getAppFn.constName? | return none
  let .str _ us := u | return none
  let p := P.getAppFn.constName!
  let special := (σ.getAppArgs[1]?.bind (·.constName?)).map fun r => p ++ .mkSimple (us ++ "_" ++ r.getString!)
  let env ← getEnv
  let n := match special with | some n => if env.contains n then n else p ++ .mkSimple us | none => p ++ .mkSimple us
  unless (← getEnv).contains n do return none
  let k ← mkConstWithFreshMVarLevels n
  let (ms, _, t) ← forallMetaTelescope (← inferType k)
  unless ← isDefEq t want do return none
  for m in ms do
    if ← m.mvarId!.isAssigned then continue
    let t ← instantiateMVars (← inferType m)
    if t.isApp && t.getAppFn == P.getAppFn then
      let some h ← inv c t.appFn! t.appArg! | return none
      m.mvarId!.assign h
    else if let some (_, l, r) := t.eq? then
      if r.isConstOf ``true && !l.hasFVar then m.mvarId!.assign rflTrue
      else if ← isDefEq l r then m.mvarId!.assign (← mkEqRefl l)
      else
        let s ← c.simp t
        unless s.expr.isTrue do return none
        m.mvarId!.assign (← mkOfEqTrue (← s.getProof))
    else
      let s ← c.simp t
      if s.expr.isTrue then m.mvarId!.assign (← mkOfEqTrue (← s.getProof)) else unless ← side m.mvarId! do return none
  return some (← instantiateMVars (mkAppN k ms))

def isInv (t : Expr) : MetaM Bool := do
  let some n := t.getAppFn.constName? | return false
  return t.isApp && (← getEnv).contains (n ++ `set)

/-- Proves the side condition g, if it can. -/
def discharge (c : Run) (g : MVarId) : TacticM Bool := g.withContext do
  let t ← instantiateMVars (← g.getType)
  if ← isInv t then
    if let some h ← inv c t.appFn! t.appArg! then g.assign h; return true
    return false
  let s ← c.simp t
  if s.expr.isTrue then g.assign (← mkOfEqTrue (← s.getProof)); return true
  let g' ← mkFreshExprSyntheticOpaqueMVar s.expr
  if ← side g'.mvarId! then g.assign (← match s.proof? with | some p => mkEqMPR p g' | none => pure g'); return true
  return false

inductive Step | next (gs : List MVarId) (sides : List MVarId := []) | stop (why : MessageData)

/-- g : W m rest becomes W m' rest, by h : m = m' (none: by computation) -/
def change (g : MVarId) (W : Expr) (m m' : Expr) (rest : Array Expr) (h : Option Expr) : MetaM MVarId := do
  let g' ← mkFreshExprSyntheticOpaqueMVar (mkAppN (mkApp W m') rest)
  match h with
  | none => g.assign g'
  | some h =>
    let τ ← inferType m
    let mot := mkLambda `x .default τ (mkAppN (mkApp W (.bvar 0)) rest)
    g.assign (mkApp4 (mkConst ``Eq.mpr [0]) (mkAppN (mkApp W m) rest) (mkAppN (mkApp W m') rest)
      (mkApp6 (mkConst ``congrArg [← getLevel τ, 1]) τ (.sort 0) m m' mot h) g')
  return g'.mvarId!

/-- g : (fun x => b) v, up to computation, becomes b[v'] for the normal form v' of v -/
def subst (c : Run) (g : MVarId) (τ : Expr) (b : Expr) (v : Expr) : MetaM MVarId := do
  let s ← c.simp v
  let g' ← mkFreshExprSyntheticOpaqueMVar (b.instantiate1 s.expr).headBeta
  match s.proof? with
  | none => g.assign g'
  | some h =>
    let mot := mkLambda `x .default τ b
    g.assign (mkApp4 (mkConst ``Eq.mpr [0]) (mkApp mot v) (mkApp mot s.expr)
      (mkApp6 (mkConst ``congrArg [← getLevel τ, 1]) τ (.sort 0) v s.expr mot h) g')
  return g'.mvarId!

/-- Applies the rule k to g, the unknown arguments by unification; the last hypothesis is the new goal. -/
def applyRule (c : Run) (g : MVarId) (k : Expr) (given : Array Expr := #[]) : TacticM (Option Step) := do
  let gt := (← instantiateMVars (← g.getType)).consumeMData
  let (ms, bs, t) ← forallMetaTelescope (← instantiateMVars (← inferType k))
  let eqn := t.eq?
  if let some (_, l, _) := eqn then
    unless ← withReducibleAndInstances (isDefEq l (mkApp (gt.getArg! 1) (gt.getArg! 2))) do return none
  else unless ← withReducibleAndInstances (isDefEq t gt) do return none
  let mut open_ := #[]
  for m in ms, b in bs do
    if ← m.mvarId!.isAssigned then continue
    if b.isInstImplicit then m.mvarId!.assign (← synthInstance (← inferType m)) else open_ := open_.push m.mvarId!
  let mut next := none
  if eqn.isNone then next := open_.back?; open_ := open_.pop
  let mut sides := []
  let mut j := 0
  for o in open_ do
    if ← o.isAssigned then continue
    unless ← isProp (← o.getType) do continue
    if let some p := given[j]? then o.assign p; j := j + 1; continue
    unless ← discharge c o do
      if ← isInv (← instantiateMVars (← o.getType)) <&&> pure (← instantiateMVars (← o.getType)).hasExprMVar then return none
      sides := sides ++ [o]
  let mut proof := mkAppN k ms
  if let some (_, _, r) := eqn then
    let r ← instantiateMVars r
    let n ← mkFreshExprMVar (mkApp2 (gt.getArg! 3) (r.getArg! 3) (r.getArg! 4))
    proof := mkAppN (mkConst ``WP.of_eq) #[gt.getArg! 0, gt.getArg! 2, r.getArg! 3, r.getArg! 4, gt.getArg! 3, gt.getArg! 4, gt.getArg! 1, proof, n]
    next := n.mvarId!
  g.assign proof
  let some n := next | return some (.next [] sides)
  n.setKind .syntheticOpaque
  for o in sides do o.setKind .syntheticOpaque
  return some (.next [n] sides)

def rule (c : Run) (g : MVarId) (n : Name) (given : Array Expr := #[]) : TacticM Step := do
  let some s ← applyRule c g (← mkConstWithFreshMVarLevels n) given | throwError "rule {n} does not apply to {g}"
  return s

def stuckDiscr (e : Expr) : MetaM MessageData := do
  let some info ← getMatcherInfo? e.getAppFn.constName! | return ""
  return m!"{e.getAppArgs[info.getFirstDiscrPos:info.getFirstDiscrPos + info.numDiscrs].toArray}"

def step (c : Run) (g : MVarId) : TacticM Step := g.withContext do
  let t0 := (← instantiateMVars (← g.getType)).consumeMData
  -- a continuation applied to a value and a state
  if t0.isHeadBetaTarget then
    if t0.getAppNumArgs == 2 then
      let v := t0.appFn!.appArg!
      let .lam _ τ _ _ := t0.getAppFn | unreachable!
      return .next [← subst c g τ (mkApp2 t0.getAppFn (.bvar 0) t0.appArg!) v]
    return .next [← g.replaceTargetDefEq t0.headBeta]
  if t0.isForall && (← forallTelescope t0 fun _ b => pure (b.isHeadBetaTarget || b.isAppOf ``WP || b.isAppOf ``WPE)) then
    return .next [(← g.intros).2]
  if t0.isAppOfArity ``catchK 6 then return ← rule c g ``catchK.user
  let inE := t0.isAppOfArity ``WPE 7
  unless inE || t0.isAppOfArity ``WP 5 do return .stop ""
  let k := if inE then 2 else 1
  let args := t0.getAppArgs
  let W := mkAppN t0.getAppFn args[:k]
  let rest : Array Expr := args[k+1:]
  let m := args[k]!
  let ns := if inE then ``WPE else ``WP
  let mk (n : Name) (as : Array Expr) (goal : Expr) : MetaM Step := do
    let g' ← mkFreshExprSyntheticOpaqueMVar goal
    g.assign (mkApp (mkAppN (mkConst n) as) g'); return .next [g'.mvarId!]
  if m.isMData then return .next [← change g W m m.mdataExpr! rest none]
  if m.isHeadBetaTarget then return .next [← change g W m m.headBeta rest none]
  if let .letE _ τ v b _ := m then
    if v.isLambda then return .next [← change g W m (b.instantiate1 v) rest none]
    return .next [← subst c g τ (mkAppN (mkApp W b) rest) v]
  let some f := m.getAppFn.constName? | return .stop m!"head {m.getAppFn}"
  let as := m.getAppArgs
  let σ := rest[0]!
  if f == ``Bind.bind then
    let (α, β, x, fn) := (as[2]!, as[3]!, as[4]!, as[5]!)
    if !inE then
      if x.isAppOfArity ``andM 6 && (x.getArg! 4).isAppOfArity ``Pure.pure 4 then
        if let .lam _ _ (.app (.app (.app (.app (.app (.const ``ite _) _) (.app (.app (.app (.const ``Eq _) _) (.bvar 0)) _)) _) a) b) _ := fn then
          if !a.hasLooseBVars && !b.hasLooseBVars then
            if let some p ← patFalse? (x.getArg! 4).appArg! then
              return ← mk ``WP.skip #[β, σ, rest[1]!, rest[2]!, (x.getArg! 4).appArg!, x.getArg! 5, a, b, p] (mkAppN W #[b, σ, rest[1]!, rest[2]!])
      let K := mkLambda `a .default α <| mkLambda `τ .default (mkConst ``St) <| mkAppN W #[mkApp fn (.bvar 1), .bvar 0, rest[1]!, rest[2]!]
      return ← mk ``WP.bind #[α, β, σ, rest[1]!, rest[2]!, x, fn] (mkAppN t0.getAppFn #[α, x, σ, K, rest[2]!])
    else
      let K := mkLambda `a .default α <| mkLambda `τ .default (mkConst ``St) <| mkAppN W #[mkApp fn (.bvar 1), .bvar 0, rest[1]!, rest[2]!, rest[3]!]
      return ← mk ``WPE.bind #[args[0]!, α, β, σ, rest[1]!, rest[2]!, rest[3]!, x, fn] (mkAppN t0.getAppFn #[args[0]!, α, x, σ, K, rest[2]!, rest[3]!])
  if f == ``Pure.pure then
    let g' ← mkFreshExprSyntheticOpaqueMVar (mkApp2 rest[1]! as[3]! σ); g.assign (mkApp (mkAppN (mkConst (ns ++ `pure')) (args[:k].toArray ++ rest.push as[3]!)) g'); return .next [g'.mvarId!]
  if f == ``ite then
    let s ← c.simp as[1]!
    let tail := #[as[1]!, as[2]!, as[3]!, as[4]!]
    let pre := (if inE then #[args[0]!, args[1]!] else #[args[0]!]) ++ rest
    let pos (p : Expr) := mk (ns ++ `ite_pos) (pre ++ tail ++ #[p]) (mkAppN (mkApp W as[3]!) rest)
    let neg (p : Expr) := mk (ns ++ `ite_neg) (pre ++ tail ++ #[p]) (mkAppN (mkApp W as[4]!) rest)
    if s.expr.isTrue then return ← pos (← mkOfEqTrue (← s.getProof))
    if s.expr.isFalse then return ← neg (mkApp2 (mkConst ``not_of_eq_false') as[1]! (← s.getProof))
    let p ← mkFreshExprSyntheticOpaqueMVar s.expr
    if ← side p.mvarId! then return ← pos (← mkEqMPR (← s.getProof) p)
    let p ← mkFreshExprSyntheticOpaqueMVar (mkNot s.expr)
    if ← side p.mvarId! then return ← neg (← mkEqMPR (← mkCongrArg (mkConst ``Not) (← s.getProof)) p)
    unless c.split do return .stop m!"condition {s.expr}"
    let a ← mkFreshExprSyntheticOpaqueMVar (← mkArrow s.expr (mkAppN (mkApp W as[3]!) rest))
    let n ← c.simp (mkNot s.expr)
    let b ← mkFreshExprSyntheticOpaqueMVar (← mkArrow n.expr (mkAppN (mkApp W as[4]!) rest))
    let b' ← withLocalDeclD `h (mkNot s.expr) fun h => do mkLambdaFVars #[h] (mkApp b (← mkEqMP (← n.getProof) h))
    g.assign (mkAppN (mkConst (ns ++ `ite_split')) (pre ++ #[as[1]!, s.expr] ++ tail[1:] ++ #[← s.getProof, a, b']))
    return .next [a.mvarId!, b.mvarId!]
  if let some info ← getMatcherInfo? f then
    let mut g := g; let mut m := m
    for i in [info.getFirstDiscrPos:info.getFirstDiscrPos + info.numDiscrs] do
      let as := m.getAppArgs
      let s ← c.simp as[i]!
      if s.expr != as[i]! then
        g ← subst c g (← inferType as[i]!) (mkAppN (mkApp W (mkAppN m.getAppFn (as.set! i (.bvar 0)))) rest) as[i]!
        m := mkAppN m.getAppFn (as.set! i s.expr)
    if let .reduced r ← withTransparency .instances (reduceMatcher? m) then return .next [← change g W m r rest none]
    if let .reduced r ← withTransparency .default (reduceMatcher? m) then return .next [← change g W m r rest none]
    let (r, _) ← Simp.SimpM.run c.ctx {} { discharge? := fun e => do let s ← c.simp e; if s.expr.isTrue then return some (← mkOfEqTrue (← s.getProof)) else Simp.dischargeDefault? e } (Simp.simpMatchCore f m)
    match r with
    | .visit r | .done r | .continue (some r) => return .next [← change g W m r.expr rest r.proof?]
    | _ => if g != (← pure g) then return .next [g] else
           replaceMainGoal [g]; return .stop m!"match on {← stuckDiscr m}"
  if c.stop.contains f then return .stop ""
  if f == ``forIn then
    if as[1]!.isConstOf ``Lean.Loop then
      let h ← mkAppM (if inE then ``loop_eqE else ``loop_eqM) #[as[5]!, as[6]!, as[7]!]
      return .next [← change g W m (← inferType h).appArg! rest h]
    let r ← whnfCore as[5]!
    let h ← mkAppM ``range_eq #[r.getArg! 0, r.getArg! 1, r.getArg! 3, as[6]!, as[7]!]
    let m' := (← inferType h).appArg!
    let g ← change g W m m' rest h
    let bs := m'.getAppArgs
    return .next [← subst c g (mkConst ``Nat) (mkAppN (mkApp W (mkAppN m'.getAppFn (bs.set! 4 (.bvar 0)))) rest) bs[4]!]
  if f == ``rounds then
    let some n ← evalNat? as[4]! | return .stop m!"rounds {as[4]!}"
    let s ← c.simp as[5]!
    if s.expr != as[5]! then return .next [← subst c g (mkConst ``Int) (mkAppN (mkApp W (mkAppN m.getAppFn (as.set! 5 (.bvar 0)))) rest) as[5]!]
    let h ← if n == 0 then mkAppOptM ``rounds_zero #[as[0]!, as[1]!, as[5]!, as[6]!, as[2]!, as[3]!]
      else mkAppOptM ``rounds_succ #[as[0]!, as[1]!, toExpr (n - 1), as[5]!, as[6]!, as[2]!, as[3]!]
    return .next [← change g W m (← inferType h).appArg! rest h]
  if inE then
    if f == ``andM then return ← rule c g ``WPE.andM
    if f == ``orM then return ← rule c g ``WPE.orM
    if f == ``SailME.throw then return ← rule c g ``WPE.throw
    if f == ``liftM || f == ``monadLift || f == ``MonadLift.monadLift then
      return ← mk ``WPE.lift #[args[1]!, σ, rest[1]!, rest[3]!, args[0]!, rest[2]!, m.appArg!] (mkAppN (mkConst ``WP) #[args[1]!, m.appArg!, σ, rest[1]!, rest[3]!])
    return .stop m!"{f}"
  if f == ``andM then return ← rule c g ``WP.andM
  if f == ``orM then return ← rule c g ``WP.orM
  if f == ``SailME.run then return ← rule c g ``WP.runE
  if f == ``sailTryCatch then return ← rule c g ``WP.tryCatch
  -- a call: normal forms of the arguments, then a rule or the definition
  let s ← c.simp m
  if s.expr != m then return .next [← change g W m s.expr rest s.proof?]
  for r in c.rules do
    if (← specHead (← instantiateMVars (← inferType r))) == f then if let some s ← applyRule c g r then return s
  for r in (specExt.getState (← getEnv)).find? f |>.getD [] do
    if let some s ← applyRule c g (← mkConstWithFreshMVarLevels r) then return s
  let some (.defnInfo d) := (← getEnv).find? f | return .stop m!"{f}"
  unless (`X86.Functions).isPrefixOf f || (`SailX86).isPrefixOf f do return .stop m!"{f}"
  if c.trace then logInfo m!"unfold {f}"
  let fn := m.getAppFn
  let v := d.value.instantiateLevelParams d.levelParams fn.constLevels!
  let τ ← inferType fn
  let u ← getLevel τ
  let mot := mkLambda `x .default τ (mkAppN (mkApp W (mkAppN (.bvar 0) as)) rest)
  let g' ← mkFreshExprSyntheticOpaqueMVar (mkAppN (mkApp W (v.beta as)) rest)
  g.assign (mkApp4 (mkConst ``Eq.mpr [0]) (mkApp mot fn) (mkApp mot v)
    (mkApp6 (mkConst ``congrArg [u, 1]) τ (.sort 0) fn v mot (mkApp2 (mkConst ``Eq.refl [u]) τ fn)) g')
  return .next [g'.mvarId!]

attribute [sail_spec] WP.throw WP.assert WP.ubool WP.ubit WP.uint WP.unat WP.ubits WP.uvec WP.upick WP.read WP.write

partial def loop (c : Run) (g : MVarId) : TacticM (List MVarId × List MVarId) := do
  let mut g := g; let mut sides := []
  repeat
    let before ← g.withContext getLCtx
    setGoals [g]
    match ← step c g with
    | .stop why =>
      let g' ← getMainGoal
      unless (← why.toString).isEmpty do logInfo m!"stop: {why}"
      return ([g'], sides)
    | .next gs ss =>
      sides := sides ++ ss
      match gs with
      | [g'] =>
        let after ← g'.withContext getLCtx
        if after.size != before.size then
          let (a, b) ← loop (← learn c g' before.size) g'; return (a, sides ++ b)
        g := g'
      | _ =>
        let mut out := []
        for g' in gs do
          let (a, b) ← loop c g'; out := out ++ a; sides := sides ++ b
        return (out, sides)
  unreachable!
where learn (c : Run) (g : MVarId) (from_ : Nat) : TacticM Run := g.withContext do
  let mut th := c.ctx.simpTheorems
  for d in (← getLCtx).getFVarIds[from_:] do
    if ← isProp (← d.getType) then th ← th.addTheorem (.fvar d) (.fvar d)
  return { c with ctx := c.ctx.setSimpTheorems th }

syntax (name := sailRun) ("sail_run" <|> "sail_run!" <|> "sail_run?" <|> "sail_run!?") (" [" (Lean.Parser.Tactic.simpStar <|> Lean.Parser.Tactic.simpLemma),* "]")? (" using" " [" term,* "]")? (" until" " [" ident,* "]")? : tactic

@[tactic sailRun] def evalSailRun : Tactic := fun stx => withMainContext do
  let lemmas : Array (TSyntax [``Lean.Parser.Tactic.simpStar, ``Lean.Parser.Tactic.simpErase, ``Lean.Parser.Tactic.simpLemma]) := if stx[1].isNone then #[] else stx[1][1].getSepArgs.map (⟨·⟩)
  let s ← `(tactic| simp (config := { maxSteps := 10000000, failIfUnchanged := false }) only [sail_simp, seval, $lemmas,*])
  let { ctx, simprocs, .. } ← mkSimpContext s (eraseLocal := false)
  let rules ← if stx[2].isNone then pure #[] else stx[2][2].getSepArgs.mapM fun t => do
    let e ← Term.elabTerm t none; Term.synthesizeSyntheticMVars (postpone := .no); pure (← abstractMVars (← instantiateMVars e)).expr
  let stop ← if stx[3].isNone then pure #[] else stx[3][2].getSepArgs.mapM fun t => realizeGlobalConstNoOverloadWithInfo t
  let kw := (stx[0].find? (·.isAtom)).get!.getAtomVal
  let g :: others ← getUnsolvedGoals | throwError "no goal"
  let (gs, sides) ← loop { ctx, procs := simprocs, rules, stop, split := kw.contains '!', trace := kw.contains '?' } g
  setGoals (gs ++ sides ++ others)

/-- Proves an invariant (Total, Cfg, Sys T, MemRel T m, Keeps σ) of an updated state. -/
syntax (name := sailInv) "sail_inv" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
@[tactic sailInv] def evalSailInv : Tactic := fun stx => withMainContext do
  let lemmas : Array (TSyntax [``Lean.Parser.Tactic.simpStar, ``Lean.Parser.Tactic.simpErase, ``Lean.Parser.Tactic.simpLemma]) := if stx[1].isNone then #[] else stx[1][1].getSepArgs.map (⟨·⟩)
  let s ← `(tactic| simp (config := { maxSteps := 10000000, failIfUnchanged := false }) only [sail_simp, seval, $lemmas,*])
  let { ctx, simprocs, .. } ← mkSimpContext s (eraseLocal := false)
  let g ← getMainGoal
  unless ← discharge { ctx, procs := simprocs, rules := #[], stop := #[], split := false, trace := false } g do throwError "sail_inv fails: {g}"
  replaceMainGoal []

elab "sail_closed" : tactic => do
  let t := (← instantiateMVars (← getMainTarget)).consumeMData
  if t.isAppOf ``WP || t.isAppOf ``WPE then throwError "open: {t}"
macro "sail_rfl" : tactic => `(tactic| (sail_closed; first | exact ⟨rfl, rfl⟩ | (simp_all; done)))

end SailX86
