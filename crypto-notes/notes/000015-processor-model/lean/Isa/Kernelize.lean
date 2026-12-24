import Lean
/-!
# Faster evaluation in the kernel

`kernelize f` defines `f.k`, a copy of `f` and of the definitions it uses in which pattern matching,
structural recursion, instances and small definitions are unfolded down to recursors, and proves
`f.k_eq : f.k = f`.  The kernel evaluates the copy several times faster.  Nothing here is trusted: the
kernel checks each equation.  Where an equation takes the kernel too long, less is unfolded.
-/
open Lean Meta Elab

namespace Isa.Kernelize

/-- Functions that the kernel evaluates on numerals by itself. -/
def primitive : List Name :=
  [``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.div, ``Nat.mod, ``Nat.gcd, ``Nat.beq, ``Nat.ble, ``Nat.land, ``Nat.lor,
   ``Nat.xor, ``Nat.shiftLeft, ``Nat.shiftRight, ``Nat.pow, ``Nat.log2]

/-- Definitions that are written for the kernel already. -/
def ready : List Name := [`Isa.Sym.Trie.getR, `Isa.Sym.Trie.setR, `Isa.Sym.Trie.pathR]

/-! Tests, by `Decidable` instances as Lean writes them and by Boolean functions. -/
section
universe u
variable {α : Sort u}
def iteB (b : Bool) (t e : α) : α := if b = true then t else e
def iteEq (a b : Nat) (t e : α) : α := if a = b then t else e
def iteLt (a b : Nat) (t e : α) : α := if a < b then t else e
def iteLe (a b : Nat) (t e : α) : α := if a ≤ b then t else e
def iteW {w : Nat} (a b : BitVec w) (t e : α) : α := if a = b then t else e
def decB (b : Bool) : Bool := decide (b = true)
def decEq (a b : Nat) : Bool := decide (a = b)
def decLt (a b : Nat) : Bool := decide (a < b)
def decLe (a b : Nat) : Bool := decide (a ≤ b)
def decW {w : Nat} (a b : BitVec w) : Bool := decide (a = b)
noncomputable def iteB.k {α : Sort u} (b : Bool) (t e : α) : α := Bool.rec e t b
noncomputable def iteEq.k {α : Sort u} (a b : Nat) (t e : α) : α := Bool.rec e t (Nat.beq a b)
noncomputable def iteLt.k {α : Sort u} (a b : Nat) (t e : α) : α := Bool.rec e t (Nat.ble (Nat.succ a) b)
noncomputable def iteLe.k {α : Sort u} (a b : Nat) (t e : α) : α := Bool.rec e t (Nat.ble a b)
noncomputable def iteW.k {α : Sort u} {w : Nat} (a b : BitVec w) (t e : α) : α := Bool.rec e t (Nat.beq a.1.1 b.1.1)
def decB.k (b : Bool) : Bool := b
def decEq.k (a b : Nat) : Bool := Nat.beq a b
def decLt.k (a b : Nat) : Bool := Nat.ble (Nat.succ a) b
def decLe.k (a b : Nat) : Bool := Nat.ble a b
def decW.k {w : Nat} (a b : BitVec w) : Bool := Nat.beq a.1.1 b.1.1
theorem bool_ext {a b : Bool} (h : a = true ↔ b = true) : a = b := by cases a <;> cases b <;> simp_all
theorem decB.k_eq : decB.k = decB := by funext b; cases b <;> rfl
theorem decEq.k_eq : decEq.k = decEq := by funext a b; exact bool_ext (by simp [decEq.k, decEq])
theorem decLt.k_eq : decLt.k = decLt := by funext a b; exact bool_ext (by simp [decLt.k, decLt, Nat.succ_le_iff])
theorem decLe.k_eq : decLe.k = decLe := by funext a b; exact bool_ext (by simp [decLe.k, decLe])
theorem decW.k_eq : @decW.k = @decW := by
  funext w a b; exact bool_ext (by simp only [decW.k, decW, Nat.beq_eq, decide_eq_true_eq]; exact BitVec.toNat_inj)
theorem rec_decide (c : Prop) [h : Decidable c] (t e : α) : (Bool.rec e t (decide c) : α) = if c then t else e := by
  cases h <;> rfl
theorem iteB.k_eq : @iteB.k.{u} = @iteB.{u} := by funext α b t e; cases b <;> rfl
theorem iteEq.k_eq : @iteEq.k.{u} = @iteEq.{u} := by
  funext α a b t e; rw [iteEq, ← rec_decide, ← decEq, ← decEq.k_eq]; rfl
theorem iteLt.k_eq : @iteLt.k.{u} = @iteLt.{u} := by
  funext α a b t e; rw [iteLt, ← rec_decide, ← decLt, ← decLt.k_eq]; rfl
theorem iteLe.k_eq : @iteLe.k.{u} = @iteLe.{u} := by
  funext α a b t e; rw [iteLe, ← rec_decide, ← decLe, ← decLe.k_eq]; rfl
theorem iteW.k_eq : @iteW.k.{u} = @iteW.{u} := by
  funext α w a b t e; rw [iteW, ← rec_decide, ← decW, ← decW.k_eq]; rfl
end

def tests : List Name := [``iteB, ``iteEq, ``iteLt, ``iteLe, ``iteW, ``decB, ``decEq, ``decLt, ``decLe, ``decW]

/-- The names for `if` and `decide` and the arguments of a test, from its instance. -/
def test? (inst : Expr) : MetaM (Option (Name × Name × List Expr)) := do
  let inst ← whnfUntil' inst
  match inst.getAppFnArgs with
  | (``Nat.decEq, #[a, b]) => return some (``iteEq, ``decEq, [a, b])
  | (``Nat.decLt, #[a, b]) => return some (``iteLt, ``decLt, [a, b])
  | (``Nat.decLe, #[a, b]) => return some (``iteLe, ``decLe, [a, b])
  | (``Bool.decEq, #[a, b]) => return if b.isConstOf ``true then some (``iteB, ``decB, [a]) else none
  | (``BitVec.decEq, #[w, a, b]) => return some (``iteW, ``decW, [w, a, b])
  | _ => return none
where whnfUntil' (e : Expr) : MetaM Expr := do
  let e := e.headBeta
  if [``instDecidableEqNat, ``instDecidableEqBool, ``instDecidableEqBitVec].contains (e.getAppFn.constName?.getD .anonymous) then
    return ((← unfoldDefinition? e (ignoreTransparency := true)).getD e).headBeta
  return e

/-- Definitions up to this size are unfolded where they are used. -/
initialize inlineLimit : IO.Ref Nat ← IO.mkRef 24

initialize smallCache : IO.Ref (NameMap Bool) ← IO.mkRef {}

/-- The definition that is being copied. -/
initialize current : IO.Ref Name ← IO.mkRef .anonymous

/-- Copies that are made on demand get names below this one, so that modules do not clash. -/
initialize scope : IO.Ref Name ← IO.mkRef .anonymous

def inScope (c : Name) : IO Name := do
  let s ← scope.get
  return if s.isPrefixOf c then c else s ++ c

def kName (c : Name) : CoreM Name := do
  if (← getEnv).contains (c ++ `k) then return c ++ `k else return (← inScope c) ++ `k

def eqName (c : Name) : CoreM Name := return (← kName c).getPrefix ++ `k_eq

/-- The number of nodes that are visited when variables are replaced in `e`. -/
partial def openSize (e : Expr) (n : Nat := 0) : Nat :=
  if n > 200 || !e.hasFVar && !e.hasLooseBVars then n else
  match e with
  | .app f a => openSize a (openSize f (n + 1))
  | .lam _ t b _ | .forallE _ t b _ => openSize b (openSize t (n + 1))
  | .letE _ t v b _ => openSize b (openSize v (openSize t (n + 1)))
  | .mdata _ b | .proj _ _ b => openSize b (n + 1)
  | _ => n

def bodyOf : Expr → Expr
  | .lam _ _ b _ => bodyOf b
  | e => e

def freeVars (es : List Expr) : MetaM (Array Expr) := do
  let lctx ← getLCtx
  let mut s := es.foldl collectFVars {}
  for d in lctx.decls.toList.reverse.filterMap id do
    if s.fvarSet.contains d.fvarId then s := collectFVars s d.type
  return lctx.foldl (init := #[]) fun xs d => if s.fvarSet.contains d.fvarId then xs.push d.toExpr else xs

def freshName (s : String) : MetaM Name := do
  let (env, c) := (← getEnv, ← inScope (← current.get))
  let mut i := 1
  while env.contains (c ++ Name.mkSimple s!"{s}_{i}") do i := i + 1
  return c ++ Name.mkSimple s!"{s}_{i}"

def define (name : Name) (us : List Name) (type value : Expr) : MetaM Unit := do
  addDecl <| .defnDecl
    { name, levelParams := us, type, value, safety := .safe, hints := .regular (getMaxHeight (← getEnv) value + 1) }
  modifyEnv (addNoncomputable · name)

/-- The kernel accepts the declarations within a bounded effort. -/
def accepted (ds : List Declaration) : MetaM Bool := do
  let mut env := (← getEnv).toKernelEnv
  for d in ds do
    let tk ← IO.CancelToken.new
    let _ ← IO.asTask (prio := .dedicated) do IO.sleep 5000; tk.set
    match env.addDeclCore 0 4000 d (some tk) with
    | .ok e => env := e
    | .error _ => return false
  return true

/-- A large alternative becomes a definition of its own, so that it is visited only when it is taken. -/
def lift (e : Expr) : MetaM Expr := do
  if !e.hasFVar || openSize e ≤ 30 then return e
  let t ← inferType e
  let xs ← freeVars [e, t]
  let (type, value) := (← mkForallFVars xs t, ← mkLambdaFVars xs e)
  let us := (collectLevelParams (collectLevelParams {} type) value).params.toList
  let name ← freshName "kalt"
  define name us type value
  return mkAppN (.const name (us.map .param)) xs

def isRec : Name → Bool
  | .str _ s => s.startsWith "krec_"
  | _ => false

def isAlt : Name → Bool
  | .str _ s => s.startsWith "kalt_"
  | _ => false

partial def occurs (e : Expr) (i : Nat) : Nat :=
  if e.looseBVarRange ≤ i then 0 else
  match e with
  | .bvar j => if i == j then 1 else 0
  | .app f a => occurs f i + occurs a i
  | .lam _ _ b _ => occurs b (i + 1)
  | .forallE .. => 0
  | .letE _ _ v b _ => occurs v i + occurs b (i + 1)
  | .mdata _ b => occurs b i
  | .proj _ _ b => occurs b i
  | _ => 0

partial def size (e : Expr) (n : Nat := 0) (lim : Nat := 200) : Nat :=
  if n > lim then n else
  match e with
  | .app f a => size a (size f (n + 1) lim) lim
  | .lam _ _ b _ => size b (n + 1) lim
  | .letE _ _ v b _ => size b (size v (n + 1) lim) lim
  | .mdata _ b | .proj _ _ b => size b (n + 1) lim
  | _ => n

def arity : Expr → Nat
  | .lam _ _ b _ => arity b + 1
  | .mdata _ b => arity b
  | _ => 0

partial def cheap (e : Expr) : MetaM Bool := do
  match e with
  | .fvar .. | .const .. | .lit .. | .sort .. => return true
  | .mdata _ b | .proj _ _ b => cheap b
  | .lam .. => return size e ≤ 40
  | .app .. =>
    if !e.hasFVar && size e ≤ 12 then return true
    if let .const c _ := e.getAppFn then
      if let .str _ "_f" := c then return true
      if let some (.ctorInfo k) := (← getEnv).find? c then
        return ← (e.getAppArgs.extract k.numParams).allM cheap
    return false
  | _ => return false

def erased (e : Expr) : MetaM Bool := do
  let t ← inferType e
  if ← isProp t then return true
  forallTelescopeReducing t fun _ r => return r.isSort

def alwaysInline (env : Environment) (c : Name) : Bool :=
  isAuxRecursor env c || isMatcherCore env c || isNoConfusion env c || env.isProjectionFn c ||
  (match c with
   | .str _ s => s == "_f" || s == "go" && isBRecOnRecursor env c.getPrefix || s.startsWith "_sparseCasesOn" ||
       s.startsWith "match_"
   | _ => false) ||
  [``cond, ``and, ``or, ``not, ``ite, ``dite, ``Decidable.decide, ``Nat.decEq, ``Nat.decLt, ``Nat.decLe,
   ``instDecidableEqNat, ``id, ``Nat.blt, ``letFun, ``namedPattern].contains c

def ctorApp? (e : Expr) : MetaM (Option (ConstructorVal × Array Expr)) := do
  match e with
  | .lit (.natVal 0) => return (← getEnv).find? ``Nat.zero |>.bind fun | .ctorInfo k => some (k, #[]) | _ => none
  | _ =>
    let .const c _ := e.getAppFn | return none
    let some (.ctorInfo k) := (← getEnv).find? c | return none
    if e.getAppNumArgs == k.numParams + k.numFields then return some (k, e.getAppArgs) else return none

def definition? (c : Name) : MetaM (Option DefinitionVal) := do
  if primitive.contains c || ready.contains c || (`Isa.F64).isPrefixOf c || (`Isa.GF8).isPrefixOf c then return none
  let some (.defnInfo d) := (← getEnv).find? c | return none
  if d.safety != .safe || (← isIrreducible c) then return none
  -- data that is written out is left alone
  if let .const k _ := d.value.getAppFn then
    if (← getEnv).find? k matches some (.ctorInfo _) && (size d.value > 60 || !(← scope.get).isAnonymous) &&
        (← isClass? d.type).isNone then return none
  return some d

def numeral? (e : Expr) : MetaM (Option Expr) := do
  let r ← whnfD e
  return if r.isRawNatLit || r.isConstOf ``true || r.isConstOf ``false then some r else none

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
  if tests.contains c then return ← stay
  if c == ``ite then
    if let α :: _ :: inst :: r := args then
      if let some (n, _, xs) ← test? inst then return ← const n us (α :: xs ++ r)
  if c == ``Decidable.decide then
    if let [_, inst] := args then
      if let some (_, n, xs) ← test? inst then return ← const n [] xs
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

/-- The definitions called in the computational part of a term. -/
partial def callees (e : Expr) : MetaM (Array Expr) := do
  let r ← IO.mkRef (#[] : Array Expr)
  let rec visit (e : Expr) : MetaM Unit := do
    if ← erased e then return
    match e with
    | .lam n t b bi => withLocalDecl n bi t fun x => visit (b.instantiate1 x)
    | .letE n t v b _ => visit v; withLetDecl n t v fun x => visit (b.instantiate1 x)
    | .mdata _ b | .proj _ _ b => visit b
    | .app .. | .const .. =>
      let f := e.getAppFn
      if let .const c _ := f then
        if (← definition? c).isSome && !(← r.get).contains f then r.modify (·.push f)
      else visit f
      e.getAppArgs.forM visit
    | _ => pure ()
  visit e
  r.get

def abstractConsts (body : Expr) (cs : Array Expr) : MetaM Expr := do
  withLocalDeclsDND (← cs.mapM fun c => return (`g, ← inferType c)) fun xs =>
    mkLambdaFVars xs <| body.replace fun e => (cs.idxOf? e).map (xs[·]!)

/-- The type `τ₁ → .. → τₙ → σ`, for the types `τ` of the constants. -/
def arrows (cs : List Expr) (σ : Expr) : MetaM Expr :=
  cs.foldrM (fun c t => return .forallE `g (← inferType c) t .default) σ

def abstractable (lps : List Name) (body σ : Expr) (cs : Array Expr) : MetaM Bool := do
  accepted [.defnDecl
    { name := `_kernelize_test, levelParams := lps, type := ← arrows cs.toList σ, value := ← abstractConsts body cs
      hints := .opaque, safety := .safe }]

/-- The copy of `d` with the value `body`, in which the definitions `cs` are replaced by their copies. -/
def copy (d : DefinitionVal) (body : Expr) (cs : Array Expr) : MetaM (List Declaration) := do
  let t ← abstractConsts body cs
  let ks ← cs.mapM fun g => return Expr.const (← kName g.constName!) g.constLevels!
  let (kn, en) := (← kName d.name, ← eqName d.name)
  let env ← getEnv
  let value ← Core.transform (t.beta ks) (post := fun e => do
    let .const c us := e.getAppFn | return .done e
    unless tests.contains c.getPrefix || isRec c.getPrefix do return .done e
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

partial def kernelize (c : Name) : MetaM Unit := do
  let (kn, en) := (← kName c, ← eqName c)
  if (← getEnv).contains kn then return
  let some d ← definition? c | throwError "kernelize: {c} is not a definition"
  if isRec c then
    kernelize (c ++ `d)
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
    for g in all do kernelize g.constName!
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

/-- Evaluate a term in the kernel and report the effort. -/
elab "#kernel_time " t:term : command => Command.liftTermElabM do
  let e ← instantiateMVars (← Term.elabTermAndSynthesize t none)
  let (h, s) := (← IO.getNumHeartbeats, ← IO.monoMsNow)
  let r ← ofExceptKernelException (Kernel.whnf (← getEnv) {} e)
  logInfo m!"{r}: {(← IO.monoMsNow) - s} ms, {((← IO.getNumHeartbeats) - h) / 1000} k allocations"

elab "kernelize " f:ident : command => Command.liftTermElabM do
  withTheReader Core.Context ({ · with maxHeartbeats := 0 }) <| kernelize (← realizeGlobalConstNoOverloadWithInfo f)

end Isa.Kernelize
