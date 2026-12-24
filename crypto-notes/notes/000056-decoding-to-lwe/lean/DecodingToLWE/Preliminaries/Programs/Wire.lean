import DecodingToLWE.Preliminaries.Programs.Arithmetic

/-! # A tactic that finds the program

`wire` reads a function, written with sums, products, arrays and samples, and assembles the program for it from the rules.
It only builds proof terms, which the kernel checks. -/

namespace DecodingToLWE
open Lean Meta Elab Tactic

/-- `Prog.le` in the form in which the tactic applies it: first the program, which determines `c`, and then the inequality. -/
theorem Prog.le' {B : Prims} {X Y : Type} [Layout X] [Layout Y] {c d : ℕ} {f : X → Law Y} (h : Prog B f c) (k : c ≤ d) :
    Prog B f d := h.le k

/-- Evaluates applications of functions, and projections of pairs. -/
partial def wireNorm (e : Expr) : MetaM Expr := do
  Meta.transform (← instantiateMVars e) (post := fun e => do
    let e := e.headBeta
    if e.isAppOfArity ``Prod.fst 3 && e.appArg!.isAppOfArity ``Prod.mk 4 then return .done e.appArg!.appFn!.appArg!
    if e.isAppOfArity ``Prod.snd 3 && e.appArg!.isAppOfArity ``Prod.mk 4 then return .done e.appArg!.appArg!
    if e.isAppOfArity ``id 2 then return .done e.appArg!
    return .done e)

/-- An unknown value of a type, with its pairs written out to the given depth. -/
partial def wireTuple (ty : Expr) (depth : Nat) : MetaM Expr := do
  let t ← whnfR ty
  if depth > 0 && t.isAppOfArity ``Prod 2 then
    mkAppM ``Prod.mk #[← wireTuple t.appFn!.appArg! (depth - 1), ← wireTuple t.appArg! (depth - 1)]
  else mkFreshExprMVar ty

/-- 2 for a matrix, 1 for a vector and 0 for anything else. -/
def wireShape (t : Expr) : MetaM Nat := do
  let ty ← whnfR (← inferType t)
  return if ty.isAppOf ``Matrix then 2 else if ty.isForall then 1 else 0

def wireHead (b : Expr) : Expr := (if b.isAppOfArity ``Pure.pure 4 then b.appArg! else b).getAppFn

/-- Recognizes the body `b` as a call to the known program `h`. -/
def wireCall (g : MVarId) (x b h : Expr) : MetaM (Option (List MVarId)) := do
  for depth in [0, 1, 2, 3] do
    let s ← saveState
    let (as, _, ty) ← forallMetaTelescope (← inferType h)
    let ty ← whnfR ty
    unless ty.isAppOfArity ``Prog 7 do return none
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
        let h' ← if ← withReducible (isDefEq (ty.getArg! 0) (tgt.getArg! 0)) then pure h' else g.withContext do
          let inst ← synthInstance (mkApp2 (mkConst ``Within) (ty.getArg! 0) (tgt.getArg! 0))
          instantiateMVars (mkAppN (mkConst ``Within.lift) #[ty.getArg! 0, tgt.getArg! 0, inst, ty.getArg! 1,
            ty.getArg! 2, ty.getArg! 3, ty.getArg! 4, ty.getArg! 5, ty.getArg! 6, h'])
        let c ← g.withContext (mkFreshExprMVar (mkConst ``Nat))
        let hf ← g.withContext do
          mkFreshExprSyntheticOpaqueMVar (← mkAppOptM ``Fn
            #[tgt.getArg! 0, tgt.getArg! 1, dom, tgt.getArg! 3, ty.getArg! 3, f, c])
        let pf ← g.withContext (mkAppM ``Prog.call #[h', hf])
        if ← isDefEq (tgt.getArg! 6) ((← inferType pf).getArg! 6) then
          g.assign (← mkExpectedTypeHint pf tgt)
          return some [hf.mvarId!]
    s.restore
  return none

/-- The rule for the outermost operation of the body `b`. -/
def wireRule (cell : Bool) (x b : Expr) : MetaM (Option Name) := do
  let dep (e : Expr) := e.containsFVar x.fvarId!
  let pick (t : Expr) (a v m : Name) : MetaM (Option Name) := do
    return some (match ← wireShape t with | 0 => a | 1 => v | _ => m)
  if !b.isAppOfArity ``Pure.pure 4 then
    if !dep b then return ``Prog.draw
    match b.getAppFnArgs with
    | (``Bind.bind, _) => return ``Prog.bind
    | (``Functor.map, _) => return ``Prog.map
    | (``Law.pi, _) | (``Law.iid, _) => return ``Prog.pi
    | (``ite, as) => return if dep as[1]! then (if cell then ``Prog.iteCell else ``Prog.iteWide) else ``Prog.iteStatic
    | _ => return none
  let t := b.appArg!
  if t == x then return ``Fn.id
  if !dep t then return ``Fn.const
  if t.isLambda then return ``Fn.array
  let ar (n : Name) (k : Nat) := t.isAppOfArity n k
  if ar ``Prod.fst 3 then return ``Fn.fst
  if ar ``Prod.snd 3 then return ``Fn.snd
  if ar ``Prod.mk 4 then return ``Fn.pair
  if ar ``ite 5 then return if dep (t.getArg! 1) then (if cell then ``Fn.iteCell else ``Fn.iteWide) else ``Fn.iteStatic
  if ar ``HAdd.hAdd 6 then return ← pick t ``Fn.add ``Fn.addVec ``Fn.addMat
  if ar ``HSub.hSub 6 then return ← pick t ``Fn.sub ``Fn.subVec ``Fn.subMat
  if ar ``HMul.hMul 6 then return ← pick t ``Fn.mul ``Fn.mulVecs ``Fn.mulMat
  if ar ``Neg.neg 3 then return ← pick t ``Fn.neg ``Fn.negVec ``Fn.negMat
  if ar ``HSMul.hSMul 6 then return ``Fn.smulVec
  if ar ``Finset.sum 5 then return ← pick t ``Fn.sum ``Fn.sumVec ``Fn.sumVec
  if t.isAppOf ``dotProduct then return ``Fn.dot
  if ar ``Matrix.mulVec 7 then return ``Fn.mulVec
  if ar ``Matrix.vecMul 7 then return ``Fn.vecMul
  if ar ``Matrix.transpose 4 then return ``Fn.transpose
  if ar ``Matrix.submatrix 8 then return ``Fn.submatrix
  if ar ``DFunLike.coe 6 && (t.getArg! 4).isAppOf ``Matrix.of then return ``Fn.of
  if ar ``Sum.elim 5 then return ``Fn.sumElim
  if ar ``Function.comp 5 then return ``Fn.reindex
  if ar ``Decidable.decide 2 then
    let p := t.getArg! 0
    if p.isAppOf ``Not then return ``Fn.not
    if p.isAppOf ``And then return ``Fn.and
    if p.isAppOfArity ``Eq 3 then
      if (p.getArg! 2).isConstOf ``Bool.true then return ``Fn.decideTrue
      return ← pick (p.getArg! 2) ``Fn.eq ``Fn.eqVec ``Fn.eqVec
    return none
  if t.isApp && dep t.appFn! then
    if dep t.appArg! then return (if cell then ``Fn.lookupCell else ``Fn.lookupWide)
    return if (← wireShape t.appFn!) == 2 then ``Fn.row else ``Fn.get
  return none

/-- Applies the known programs `hs` and the rules for as long as possible, and returns the goals that are left. -/
partial def wireGo (hs : Array Expr) (g : MVarId) : MetaM (List MVarId) := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  if ty.isForall then return ← wireGo hs (← g.intro1).2
  let ty ← whnfR ty
  unless ty.isAppOfArity ``Prog 7 do return [g]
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

/-- `wire [h₁, …]` proves `Prog B f c`, using the given programs as subroutines. It leaves an inequality between costs. -/
syntax "wire" (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| wire $[[$hs,*]]?) => withMainContext do
    let hs ← ((hs.map (·.getElems)).getD #[]).mapM fun h => Tactic.elabTerm h none
    match ← (← getMainGoal).apply (mkConst ``Prog.le') with
    | p :: k :: _ => do
      let rest ← wireGo hs p
      replaceMainGoal (rest ++ [k])
    | _ => throwError "wire: not a Prog goal"

end DecodingToLWE
