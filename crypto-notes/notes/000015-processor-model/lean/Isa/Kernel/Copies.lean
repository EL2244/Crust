import Isa.Kernelize
/-! # Copies for the kernel that are made on demand

The walk of `Isa/Kernelize.lean`, with one more case: the two sides of any decided relation are copied as well.  Not trusted. -/
open Lean Meta Elab
namespace Isa.Kernelize
universe u
variable {α : Sort u} {β : Type} {r : β → β → Prop}
def iteRel (d : ∀ a b, Decidable (r a b)) (a b : β) (t e : α) : α := @ite α (r a b) (d a b) t e
def decRel (d : ∀ a b, Decidable (r a b)) (a b : β) : Bool := @decide (r a b) (d a b)
noncomputable def iteRel.k (d : ∀ a b, Decidable (r a b)) (a b : β) (t e : α) : α := Decidable.rec (fun _ => e) (fun _ => t) (d a b)
noncomputable def decRel.k (d : ∀ a b, Decidable (r a b)) (a b : β) : Bool := Decidable.rec (fun _ => false) (fun _ => true) (d a b)
theorem iteRel.k_eq : @iteRel.k.{u} = @iteRel.{u} := by funext α β r d a b t e; unfold iteRel.k iteRel; cases d a b <;> rfl
theorem decRel.k_eq : @decRel.k = @decRel := by funext β r d a b; unfold decRel.k decRel; cases d a b <;> rfl
end Isa.Kernelize

namespace Isa.Kernel.Copies
open Isa.Kernelize hiding apply goArgs const direct small go copy kName eqName

/-- A second copy, `c.k2`, goes before the one that a module below has made. -/
def kName (c : Name) : CoreM Name := do if (← getEnv).contains (c ++ `k2) then return c ++ `k2 else Kernelize.kName c
def eqName (c : Name) : CoreM Name := do if (← getEnv).contains (c ++ `k2) then return c ++ `k2_eq else Kernelize.eqName c

def tests' : List Name := ``iteRel :: ``decRel :: tests

def relation? (p inst : Expr) : MetaM (Option (List Expr)) := do
  let (.app (.app r a) b, .app (.app d a') b') := (p.consumeMData, inst.consumeMData) | return none
  if a != a' || b != b' || a.isFVar && b.isFVar then return none
  let β ← inferType a
  unless (← whnfD (← inferType β)) == mkSort 1 && (← isDefEq β (← inferType b)) do return none
  let ty ← withLocalDeclD `x β fun x => withLocalDeclD `y β fun y => mkForallFVars #[x, y] (mkApp (mkConst ``Decidable) (mkApp2 r x y))
  return if ← isDefEq (← inferType d) ty then some [β, r, d, a, b] else none

mutual
/-- Apply `f` to `args`, sharing arguments that are used more than once. -/
partial def apply (f : Expr) (args : List Expr) : MetaM Expr := do
  match f, args with
  | .mdata _ f, _ => apply f args
  | .lam n t b _, a :: r =>
    if occurs b 0 ≤ 1 || (← cheap a) || (← erased a) then apply (b.instantiate1 a) r
    else
      let a ← go a
      if ← cheap a then apply (b.instantiate1 a) r else
      withLetDecl n t a (nondep := true) fun x => do
        let b ← apply (b.instantiate1 x) r
        if occurs (b.abstract #[x]) 0 ≤ 1 then
          return (b.replace fun e => if e.isApp && e.getAppFn == x then some (a.beta e.getAppArgs) else none).replaceFVar x a
        mkLetFVars #[x] b (generalizeNondepLet := false)
  | .letE n t v b nd, _ :: _ => if nd then apply (.lam n t b .default) (v :: args) else apply (b.instantiate1 v) args
  | .app .., _ => apply f.getAppFn (f.getAppArgs.toList ++ args)
  | .const c us, _ => const c us args
  | _, [] => go f
  | .proj .., _ =>
    let f' ← go f
    if f'.isLambda then apply f' args else return mkAppN f' (← goArgs args)
  | _, _ => return mkAppN f (← goArgs args)

partial def goArgs (args : List Expr) : MetaM (Array Expr) :=
  args.toArray.mapM fun a => do if ← erased a then Core.betaReduce a else go a

partial def const (c : Name) (us : List Level) (args : List Expr) : MetaM Expr := do
  let env ← getEnv
  let stay := do
    let e := mkAppN (.const c us) (← goArgs args)
    if primitive.contains c && e.getAppArgs.all (·.rawNatLit?.any (· < 2 ^ 128)) && args.length == 2 &&
        (c != ``Nat.pow && c != ``Nat.shiftLeft || e.appArg!.rawNatLit?.any (· ≤ 128)) then
      return (← numeral? e).getD e
    return e
  if tests'.contains c then return ← stay
  if c == ``ite then
    if let α :: p :: inst :: r := args then
      if let some (n, _, xs) ← test? inst then return ← const n us (α :: xs ++ r)
      if let some xs ← relation? p inst then return ← const ``iteRel us (α :: xs ++ r)
  if c == ``Decidable.decide then
    if let [p, inst] := args then
      if let some (_, n, xs) ← test? inst then return ← const n [] xs
      if let some xs ← relation? p inst then return ← const ``decRel [] xs
  match env.find? c with
  | some (.recInfo r) =>
    let i := r.getMajorIdx
    if h : i < args.length then
      let mut major ← go args[i]
      if major.isFVar && i + 1 < args.length && r.numIndices == 0 && isStructure env r.getMajorInduct then
        if let [rule] := r.rules then
          major := mkAppN (mkAppN (.const rule.ctor us.tail) (args.take r.numParams).toArray)
            ((List.range rule.nfields).toArray.map (.proj r.getMajorInduct · major))
      match ← ctorApp? major with
      | some (k, fs) =>
        let some rule := r.rules.find? (·.ctor == k.name) | stay
        let rhs := rule.rhs.instantiateLevelParams r.levelParams us
        apply (rhs.beta (args.take (r.numParams + r.numMotives + r.numMinors)).toArray)
          ((fs.extract k.numParams).toList ++ args.drop (i + 1))
      | none =>
        let first := r.numParams + r.numMotives
        let pre ← (← goArgs (args.take i)).mapIdxM fun j a =>
          if first ≤ j && j < first + r.numMinors then lift a else pure a
        return mkAppN (mkApp (mkAppN (.const c us) pre) major) (← goArgs (args.drop (i + 1)))
    else stay
  | some (.defnInfo _) =>
    let some d ← definition? c | stay
    if isBRecOnRecursor env c then
      if let some e ← direct c us args then return e
      setEnv env
    if let some p := env.getProjectionFnInfo? c then
      if p.fromClass then
        if let some e ← withTransparency .default <| unfoldProjInst? (mkAppN (.const c us) args.toArray) then
          return ← apply e []
        if h : p.numParams < args.length then
          let inst ← whnfD args[p.numParams]
          if let some (k, fs) ← ctorApp? inst then
            return ← apply fs[k.numParams + p.i]! (args.drop (p.numParams + 1))
    let v := d.value.instantiateLevelParams d.levelParams us
    if alwaysInline env c || args.length ≥ arity v && (← small d) then apply v args else stay
  | _ => stay

/-- Recursion in which only the values at the immediate parts are used needs no table of earlier values. -/
partial def direct (c : Name) (us : List Level) (args : List Expr) : MetaM (Option Expr) := do
  let some (.recInfo r) := (← getEnv).find? (c.getPrefix ++ `rec) | return none
  unless r.numMotives == 1 && r.numIndices == 0 && args.length ≥ r.numParams + 3 do return none
  let params := (args.take r.numParams).toArray
  let (motive, major, f) := (args[r.numParams]!, args[r.numParams + 1]!, args[r.numParams + 2]!)
  let xs ← freeVars (motive :: f :: params.toList)
  withLocalDeclD `t (← inferType major) fun t => do
  let old := mkAppN (.const c us) (params ++ #[motive, t, f])
  let some (.proj _ _ g) ← unfoldDefinition? old (ignoreTransparency := true) | return none
  let some g ← unfoldDefinition? g (ignoreTransparency := true) | return none
  let mut minors := #[]
  for rule in r.rules, m in g.headBeta.getAppArgs.extract (r.numParams + 1) do
    let m? ← lambdaTelescope m fun ys b => do
      let (``PProd.mk, #[_, _, a, _]) := b.getAppFnArgs | return none
      let ihs := ys.extract rule.nfields
      let tys ← ihs.mapM fun y => do whnfD (← inferType y)
      unless tys.all (·.isAppOfArity ``PProd 2) do return none
      withLocalDeclsDND (tys.map fun ty => (`ih, ty.appFn!.appArg!.headBeta)) fun p => do
      withLocalDeclsDND (tys.map fun ty => (`below, ty.appArg!)) fun q => do
        let pairs := (List.range ihs.size).toArray.map fun j =>
          mkApp4 (.const ``PProd.mk tys[j]!.getAppFn.constLevels!) tys[j]!.appFn!.appArg! tys[j]!.appArg! p[j]! q[j]!
        let a ← go (a.replaceFVars ihs pairs)
        if q.any (a.containsFVar ·.fvarId!) then return none
        return some (← mkLambdaFVars (ys.extract 0 rule.nfields ++ p) a)
    let some m := m? | return none
    minors := minors.push m
  let motive ← Core.betaReduce motive
  let new := mkAppN (.const r.name us) (params ++ #[motive] ++ (← minors.mapM lift) ++ #[t])
  let type ← mkForallFVars (xs.push t) (motive.beta #[t])
  let (oldV, newV) := (← mkLambdaFVars (xs.push t) old, ← mkLambdaFVars (xs.push t) new)
  let ls := (collectLevelParams (collectLevelParams (collectLevelParams {} type) oldV) newV).params.toList
  let name ← freshName "krec"
  define name ls type oldV
  define (name ++ `d) ls type newV
  let (o, n) := (Expr.const name (ls.map .param), Expr.const (name ++ `d) (ls.map .param))
  let u ← getLevel (motive.beta #[t])
  let stmt ← mkLambdaFVars #[t] (mkApp3 (.const ``Eq [u]) (motive.beta #[t]) (mkAppN n (xs.push t)) (mkAppN o (xs.push t)))
  let mut prf := mkAppN (.const r.name (.zero :: us.tail)) (params.push stmt)
  for rule in r.rules, m in minors do
    let step ← forallTelescope (← whnfD (← inferType prf)).bindingDomain! fun ys _ => do
      let mut l := mkAppN m (ys.extract 0 rule.nfields)
      let mut r := l
      let mut ty ← instantiateForall (← inferType m) (ys.extract 0 rule.nfields)
      let mut h := mkApp2 (.const ``Eq.refl [← getLevel ty]) ty l
      for ih in ys.extract rule.nfields do
        let some (α, a, b) := (← inferType ih).headBeta.eq? | throwError "kernelize: induction hypothesis"
        let β := ty.bindingBody!
        h := mkApp8 (.const ``congr [← getLevel α, ← getLevel β]) α β l r a b h ih
        (l, r, ty) := (mkApp l a, mkApp r b, β)
      mkLambdaFVars ys h
    prf := mkApp prf step
  prf := mkApp prf t
  for x in (xs.push t).reverse do prf ← mkFunExt (← mkLambdaFVars #[x] prf)
  let thm := Declaration.thmDecl
    { name := name ++ `d_eq, levelParams := ls, type := mkApp3 (.const ``Eq [← getLevel type]) type n o, value := prf }
  unless ← accepted [thm] do return none
  addDecl thm
  return mkAppN (mkApp (mkAppN o xs) (← go major)) (← goArgs (args.drop (r.numParams + 3)))

partial def small (d : DefinitionVal) : MetaM Bool := do
  let limit ← inlineLimit.get
  if isAlt d.name || isRec d.name || size d.value > limit then return false
  if let some b := (← smallCache.get).find? d.name then return b
  let env ← getEnv
  let b := openSize (bodyOf (← go d.value)) ≤ limit
  setEnv env
  smallCache.modify (·.insert d.name b)
  return b

partial def go (e : Expr) : MetaM Expr := do
  match e with
  | .mdata _ b => go b
  | .lam n t b bi => withLocalDecl n bi t fun x => do
      let b := b.instantiate1 x
      mkLambdaFVars #[x] (← if ← erased b then pure b else go b)
  | .letE n t v b nd => if nd then apply (.lam n t b .default) [v] else go (b.instantiate1 v)
  | .proj s i b =>
    let b ← go b
    match ← ctorApp? b with
    | some (k, fs) => return fs[k.numParams + i]!
    | none => return .proj s i b
  | .app .. | .const .. => apply e []
  | _ => return e
end

/-- The copy of `d` with the value `body`, in which the definitions `cs` are replaced by their copies. -/
def copy (d : DefinitionVal) (body : Expr) (cs : Array Expr) : MetaM (List Declaration) := do
  let t ← abstractConsts body cs
  let ks ← cs.mapM fun g => return Expr.const (← kName g.constName!) g.constLevels!
  let (kn, en) := (← kName d.name, ← eqName d.name)
  let env ← getEnv
  let value ← Core.transform (t.beta ks) (post := fun e => do
    let .const c us := e.getAppFn | return .done e
    unless tests'.contains c.getPrefix || isRec c.getPrefix do return .done e
    let some (.defnInfo v) := env.find? c | return .done e
    unless e.getAppNumArgs ≥ arity v.value do return .done e
    return .done ((v.value.instantiateLevelParams v.levelParams us).beta e.getAppArgs))
  let us := d.levelParams.map Level.param
  let τ ← arrows cs.toList d.type
  let mut prf := mkApp2 (.const ``Eq.refl [← getLevel τ]) τ t
  let mut l := t
  let mut r := t
  for i in [0:cs.size] do
    let g := cs[i]!
    let α ← inferType g
    let β ← arrows (cs.toList.drop (i + 1)) d.type
    prf := mkApp8 (.const ``congr [← getLevel α, ← getLevel β]) α β l r ks[i]! g prf
      (.const (← eqName g.constName!) g.constLevels!)
    l := mkApp l ks[i]!
    r := mkApp r g
  return [
    .defnDecl { name := kn, levelParams := d.levelParams, type := d.type, value, safety := .safe
                hints := .regular (getMaxHeight (← getEnv) value + 1) },
    .thmDecl { name := en, levelParams := d.levelParams, value := prf
               type := mkApp3 (.const ``Eq [← getLevel d.type]) d.type (.const kn us) (.const d.name us) }]

partial def make (c : Name) : MetaM Unit := do
  let (kn, en) := (← kName c, ← eqName c)
  if (← getEnv).contains kn then return
  let some d ← definition? c | throwError "kernelize: {c} is not a definition"
  if isRec c then
    make (c ++ `d)
    let us := d.levelParams.map Level.param
    define kn d.levelParams d.type (← getConstInfoDefn (← kName (c ++ `d))).value
    addDecl <| .thmDecl
      { name := en, levelParams := d.levelParams
        value := ← mkEqTrans (.const (← eqName (c ++ `d)) us) (.const (c ++ `d_eq) us)
        type := mkApp3 (.const ``Eq [← getLevel d.type]) d.type (.const kn us) (.const c us) }
    return
  let attempt (limit : Nat) : MetaM (Option (List Declaration)) := do
    inlineLimit.set limit
    current.set c
    let body ← if isAlt c || isRec c.getPrefix then pure d.value else instantiateMVars (← go d.value)
    let all ← callees body
    for g in all do make g.constName!
    let mut cs := all
    unless ← abstractable d.levelParams body d.type cs do
      cs := #[]
      for g in all do
        if ← abstractable d.levelParams body d.type (cs.push g) then cs := cs.push g
    let ds ← copy d body cs
    return if ← accepted ds then some ds else none
  let ds ← match ← attempt 24 with
    | some ds => pure ds
    | none =>
      match ← attempt 0 with
      | some ds => pure ds
      | none => logInfo m!"kernelize: {c} is left as it is"; copy d d.value #[]
  for x in ds do addDecl x
  modifyEnv (addNoncomputable · kn)

elab_rules : command
  | `(kernelize $f:ident) => Command.liftTermElabM do
    withTheReader Core.Context ({ · with maxHeartbeats := 0 }) <| make (← realizeGlobalConstNoOverload f)

end Isa.Kernel.Copies
