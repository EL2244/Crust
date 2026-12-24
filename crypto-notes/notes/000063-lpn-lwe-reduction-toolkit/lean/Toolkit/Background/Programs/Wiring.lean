import Toolkit.Background.Programs.Tactics
/-! The tactic `wire` does the work of `prog` for large terms: it picks each rule by looking at the syntax of the term. -/
namespace Toolkit
open Classical Law Matrix Fintype

theorem Computes.sumVec {B : Operations} {X R n ι : Type} [Layout X] [Ring R] [Finite R] [Arith B R] [Fintype n] {c : ℕ}
    {s : Finset ι} {f : X → ι → n → R} (h : ∀ i, Computes B (fun x => f x i) c) :
    Computes B (fun x => ∑ i ∈ s, f x i) (s.card * (c + card n * 2) + card n) := by
  induction s using Finset.induction_on with
  | empty => exact Computes.congr ((Computes.const (y := 0)).le (by simp)) (by simp)
  | insert a s ha ih =>
    exact Computes.congr (((h a).addVec ih).le (by rw [Finset.card_insert_of_notMem ha]; exact le_of_eq (by ring)))
      fun _ => Finset.sum_insert ha

open Lean Meta Elab Tactic

partial def wireNorm (e : Expr) : MetaM Expr := do
  Meta.transform (← instantiateMVars e) (post := fun e => do
    let e := e.headBeta
    if e.isAppOfArity ``Prod.fst 3 && e.appArg!.isAppOfArity ``Prod.mk 4 then return .done e.appArg!.appFn!.appArg!
    if e.isAppOfArity ``Prod.snd 3 && e.appArg!.isAppOfArity ``Prod.mk 4 then return .done e.appArg!.appArg!
    if e.isAppOfArity ``id 2 then return .done e.appArg!
    return .done e)

partial def wireTuple (ty : Expr) (depth : Nat) : MetaM Expr := do
  let t ← whnfR ty
  if depth > 0 && t.isAppOfArity ``Prod 2 then
    mkAppM ``Prod.mk #[← wireTuple t.appFn!.appArg! (depth - 1), ← wireTuple t.appArg! (depth - 1)]
  else mkFreshExprMVar ty

/-- 0 = scalar, 1 = vector, 2 = matrix. -/
def wireShape (t : Expr) : MetaM Nat := do
  let ty ← whnfR (← inferType t)
  return if ty.isAppOf ``Matrix then 2 else if ty.isForall then 1 else 0

def wireHead (b : Expr) : Expr := (if b.isAppOfArity ``Pure.pure 4 then b.appArg! else b).getAppFn

/-- Try to read the body `b` (in the variable `x`) as a call of `h`. -/
def wireCall (g : MVarId) (x b h : Expr) : MetaM (Option (List MVarId)) := do
  for depth in [0, 1, 2, 3] do
    let s ← saveState
    let (as, _, ty) ← forallMetaTelescope (← inferType h)
    let ty ← whnfR ty
    unless ty.isAppOfArity ``Program 7 do return none
    let dom := ty.getArg! 1
    let y ← if dom.isConstOf ``Unit then pure (mkConst ``Unit.unit) else wireTuple dom depth
    let hb ← wireNorm (← wireNorm (mkApp (ty.getArg! 5) y))
    let (p, q) := (wireHead hb, wireHead b)
    if hb.isAppOfArity ``Pure.pure 4 != b.isAppOfArity ``Pure.pure 4 || (p.isConst && p.constName? != q.constName?)
      || (p.isFVar && p != q) then s.restore; return none
    if ← withTransparency .instances (isDefEq hb b) then
      let y ← instantiateMVars y
      let h' ← instantiateMVars (mkAppN h as)
      if !h'.containsFVar x.fvarId! && !y.hasExprMVar then
        let f ← mkLambdaFVars #[x] y
        let tgt ← whnfR (← g.getType)
        let c ← g.withContext (mkFreshExprMVar (mkConst ``Nat))
        let hf ← g.withContext do
          mkFreshExprSyntheticOpaqueMVar (← mkAppOptM ``Computes
            #[tgt.getArg! 0, tgt.getArg! 1, dom, tgt.getArg! 3, ty.getArg! 3, f, c])
        let pf ← g.withContext (mkAppM ``Program.call #[h', hf])
        if ← isDefEq (tgt.getArg! 6) ((← inferType pf).getArg! 6) then
          g.assign (← mkExpectedTypeHint pf tgt)
          return some [hf.mvarId!]
    s.restore
  return none

def wireRule (cell : Bool) (x b : Expr) : MetaM (Option Name) := do
  let dep (e : Expr) := e.containsFVar x.fvarId!
  let pick (t : Expr) (a v m : Name) : MetaM (Option Name) := do
    return some (match ← wireShape t with | 0 => a | 1 => v | _ => m)
  if !b.isAppOfArity ``Pure.pure 4 then
    match b.getAppFnArgs with
    | (``Bind.bind, _) => return ``Program.bind
    | (``Law.map, _) => return ``Program.map
    | (``Law.pi, _) | (``Law.iid, _) => return ``Program.pi
    | (``ite, as) =>
      return if dep as[1]! then (if cell then ``Program.iteCell else ``Program.iteWide) else ``Program.iteStatic
    | (``unif, as) =>
      let ty ← whnfR as[0]!
      return if ty.isAppOf ``Matrix then ``Program.uniformMat else if ty.isForall then ``Program.uniformArray
        else ``Program.uniform
    | _ => return none
  let t := b.appArg!
  if t == x then return ``Computes.id
  if !dep t then return ``Computes.const
  if t.isLambda then return ``Computes.array
  let ar (n : Name) (k : Nat) := t.isAppOfArity n k
  if ar ``Prod.fst 3 then return ``Computes.fst
  if ar ``Prod.snd 3 then return ``Computes.snd
  if ar ``Prod.mk 4 then return ``Computes.pair
  if ar ``ite 5 then
    return if dep (t.getArg! 1) then (if cell then ``Computes.iteCell else ``Computes.iteWide) else ``Computes.iteStatic
  if ar ``HAdd.hAdd 6 then return ← pick t ``Computes.add ``Computes.addVec ``Computes.addMat
  if ar ``HSub.hSub 6 then return ← pick t ``Computes.sub ``Computes.subVec ``Computes.subMat
  if ar ``HMul.hMul 6 then return ← pick t ``Computes.mul ``Computes.mulVecs ``Computes.mulMat
  if ar ``Neg.neg 3 then return ← pick t ``Computes.neg ``Computes.negVec ``Computes.negMat
  if ar ``HSMul.hSMul 6 then return ``Computes.smulVec
  if ar ``Finset.sum 5 then return ← pick t ``Computes.sum ``Computes.sumVec ``Computes.sumVec
  if t.isAppOf ``dotProduct then return ``Computes.dot
  if ar ``Matrix.mulVec 7 then return ``Computes.mulVec
  if ar ``Matrix.vecMul 7 then return ``Computes.vecMul
  if ar ``Matrix.transpose 4 then return ``Computes.transpose
  if ar ``Matrix.submatrix 8 then return ``Computes.submatrix
  if ar ``DFunLike.coe 6 && (t.getArg! 4).isAppOf ``Matrix.of then return ``Computes.of
  if ar ``Sum.elim 5 then return ``Computes.sumElim
  if ar ``Function.comp 5 then return ``Computes.reindex
  if ar ``Decidable.decide 2 then
    let p := t.getArg! 0
    if p.isAppOf ``Not then return ``Computes.not
    if p.isAppOf ``And then return ``Computes.and
    if p.isAppOfArity ``Eq 3 then
      if (p.getArg! 2).isConstOf ``Bool.true then return ``Computes.decideTrue
      return ← pick (p.getArg! 2) ``Computes.eq ``Computes.eqVec ``Computes.eqVec
    return none
  if t.isApp && dep t.appFn! then
    if dep t.appArg! then return (if cell then ``Computes.lookupCell else ``Computes.lookupWide)
    return if (← wireShape t.appFn!) == 2 then ``Computes.row else ``Computes.get
  return none

partial def wireGo (hs : Array Expr) (g : MVarId) : MetaM (List MVarId) := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  if ty.isForall then return ← wireGo hs (← g.intro1).2
  let ty ← whnfR ty
  unless ty.isAppOfArity ``Program 7 do return [g]
  let (f, r) ← withLocalDeclD `x (ty.getArg! 1) fun x => do
    let b ← wireNorm (← wireNorm (mkApp (ty.getArg! 5) x))
    for h in hs do
      if let some gs ← wireCall g x b h then return (b, Sum.inl gs)
    return (← mkLambdaFVars #[x] b, Sum.inr (← wireRule ((ty.getArg! 4).isAppOf ``Layout.atom) x b))
  let gs ← match r with
    | .inl gs => pure gs
    | .inr none => return [← g.replaceTargetDefEq (mkAppN ty.getAppFn (ty.getAppArgs.set! 5 f))]
    | .inr (some n) =>
      let g ← g.replaceTargetDefEq (mkAppN ty.getAppFn (ty.getAppArgs.set! 5 f))
      withTransparency .instances (g.apply (mkConst n))
  let mut out := []
  for k in gs do
    if !(← k.isAssigned) && (← isProp (← k.getType)) then out := out ++ (← wireGo hs k)
  return out

syntax "wire" (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| wire $[[$hs,*]]?) => withMainContext do
    let hs ← ((hs.map (·.getElems)).getD #[]).mapM fun h => Tactic.elabTerm h none
    match ← (← getMainGoal).apply (mkConst ``Program.le') with
    | p :: k :: _ => do
      let rest ← wireGo hs p
      replaceMainGoal (rest ++ [k])
    | _ => throwError "wire: the goal is not about a program"

end Toolkit
