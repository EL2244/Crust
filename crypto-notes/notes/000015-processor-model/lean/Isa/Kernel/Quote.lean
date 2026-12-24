import Lean
/-!
# Values as terms

`quoteValue` writes a value that compiled code has computed as a term made of constructors.  Parts that
are shared in memory are shared in the term, and large parts become definitions of their own.
In proofs the kernel checks the terms.  Where a statement names such a term (`written%` in note 000002), this code is trusted.
-/
set_option autoImplicit true
namespace Isa.Kernel
open Lean Meta

abbrev Obj := NonScalar

/-- How values of a type are taken apart: for each constructor, its application to the parameters and
its type; and compiled code that returns the number of the constructor and the fields that exist at run time. -/
structure Shape where
  ctors : Array (Expr × Expr)
  split : Obj → Nat × Array Obj
  /-- which fields exist at run time -/
  kept : Array (Array Bool)
  /-- the last such field, if it has the same type -/
  tail : Array (Option Nat)

instance : Inhabited Shape := ⟨⟨#[], fun _ => (0, #[]), #[], #[]⟩⟩

structure Store where
  shapes : Std.HashMap Expr Shape := {}
  makers : Std.HashMap Expr (Nat → Array Obj → Obj) := {}
  visited : NameSet := {}                       -- definitions whose constants have their values
  seen : Std.HashMap USize (Expr × Nat) := {}    -- term, nodes that are not yet behind a definition
  alive : Array Obj := #[]
  built : Std.HashMap USize Obj := {}           -- values of terms, by their addresses
  terms : Array Expr := #[]
  same : Std.HashMap (Expr × Expr) Bool := {}
  aligned : NameSet := {}
  values : NameMap Obj := {}                    -- values of constants that have no code
  computed : NameMap Nat := {}                  -- constants in `values` that are not written out, with their cost
  solved : NameMap (Expr × Expr) := {}          -- their values written out, with the proof
  small : Std.HashSet Expr := {}                -- small terms, each kept once
  proved : Std.HashMap Expr (Expr × Expr) := {} -- long terms with their values and proofs
  given : Std.HashMap Expr Expr := {}           -- results of `value%`
  count : Nat := 0
  deriving Inhabited

initialize saved : IO.Ref Store ← IO.mkRef {}

abbrev M := ReaderT (IO.Ref Store) MetaM

/-- Works on a reference that belongs to one thread, so that the tables are changed in place. -/
def M.run (x : M α) : MetaM α := do
  let r ← IO.mkRef (← saved.swap {})
  let h ← IO.getNumHeartbeats
  try withTheReader Core.Context ({ · with maxHeartbeats := 0 }) (x r)
  finally saved.set (← r.swap {}); IO.setNumHeartbeats h

def isErased (t : Expr) : MetaM Bool := do
  if ← isProp t then return true
  forallTelescopeReducing t fun _ r => return r.isSort

unsafe def mkShape (ty : Expr) : MetaM Shape := do
  let .const n us := ty.getAppFn | throwError "cannot write out values of type {ty}"
  let .inductInfo i ← getConstInfo n | throwError "cannot write out values of type {ty}"
  unless i.numIndices = 0 do throwError "cannot write out values of type {ty}"
  let ps := ty.getAppArgs
  let obj := mkConst ``NonScalar
  let res := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Nat) (mkApp (mkConst ``List [0]) obj)
  let mut ctors := #[]
  let mut alts := #[]
  let mut kept := #[]
  let mut tail := #[]
  for c in i.ctors, k in [0:i.ctors.length] do
    let f := mkAppN (mkConst c us) ps
    let t ← instantiateForall (← inferType (mkConst c us)) ps
    ctors := ctors.push (f, t)
    kept := kept.push (← forallTelescope t fun xs _ => xs.mapM fun x => return !(← isErased (← inferType x)))
    tail := tail.push <| ← forallTelescope t fun xs _ => do
      let some l := (List.range xs.size).reverse.find? (kept.back![·]!) | return none
      return if (← whnfD (← inferType xs[l]!)) == ty then some l else none
    alts := alts.push <| ← forallTelescope t fun xs _ => do
      let mut l := []
      for x in xs.reverse do
        let xt ← inferType x
        unless ← isErased xt do l := mkApp3 (mkConst ``unsafeCast [← getLevel xt, 1]) xt obj x :: l
      mkLambdaFVars xs (mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``Nat) (mkApp (mkConst ``List [0]) obj)
        (mkRawNatLit k) (← mkListLit obj l))
  let e ← withLocalDeclD `x ty fun x => do
    mkLambdaFVars #[x] (mkAppN (mkApp (mkApp (mkAppN (mkConst (mkCasesOnName n) (1 :: us)) ps) (.lam `x ty res .default)) x) alts)
  let f ← evalExpr (Obj → Nat × List Obj) (← mkArrow ty res) e (safety := .unsafe)
  return ⟨ctors, fun o => let r := f o; (r.1, r.2.toArray), kept, tail⟩

unsafe def shapeOf (ty : Expr) : M Shape := do
  if let some s := (← (← readThe (IO.Ref Store)).get).shapes[ty]? then return s
  let s ← mkShape (← whnfD ty)
  (← readThe (IO.Ref Store)).modify fun st => { st with shapes := st.shapes.insert ty s }
  return s

unsafe def isBoxed (o : Obj) : Bool := ptrAddrUnsafe o % 2 == 1

def freshName (s : String) : M Name := do
  let base := `_kernel ++ (← getMainModule)
  repeat
    let k ← (← readThe (IO.Ref Store)).modifyGet fun st => (st.count, { st with count := st.count + 1 })
    let n := base ++ Name.mkSimple s!"{s}{k}"
    unless (← getEnv).contains n do return n
  unreachable!

def addPlain (name : Name) (type value : Expr) : MetaM Expr := do
  addDecl <| .defnDecl { name, levelParams := [], type, value, hints := .abbrev, safety := .safe }
  modifyEnv (addNoncomputable · name)
  return mkConst name

/-- The term of an earlier call, if its definitions still exist. -/
unsafe def known? (o : Obj) : M (Option (Expr × Nat)) := do
  if isBoxed o then return none
  let some r := (← (← readThe (IO.Ref Store)).get).seen[ptrAddrUnsafe o]? | return none
  if let .const c _ := r.1 then
    unless (← getEnv).contains c do return none
    if (← (← readThe (IO.Ref Store)).get).computed.contains c then return none
  return some r

unsafe def remember (o : Obj) (e : Expr) (n : Nat) : M Unit := do
  unless isBoxed o || n ≤ 3 && !e.isConst do     -- small objects may be shared by values of different types
    (← readThe (IO.Ref Store)).modify fun st => { st with seen := st.seen.insert (ptrAddrUnsafe o) (e, n), alive := st.alive.push o }

unsafe def builtin? (ty : Expr) (o : Obj) : MetaM (Option Expr) := do
  match ty.getAppFn.constName? with
  | some ``Nat => return mkRawNatLit (unsafeCast o)
  | some ``Int => return match (unsafeCast o : Int) with
    | .ofNat n => mkApp (mkConst ``Int.ofNat) (mkRawNatLit n)
    | .negSucc n => mkApp (mkConst ``Int.negSucc) (mkRawNatLit n)
  | some ``BitVec =>
    let some w ← (evalNat ty.appArg!).run | throwError "width of {ty}"
    return mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit w) (mkRawNatLit (unsafeCast o))
  | some ``String => return mkStrLit (unsafeCast o)
  | _ => return none

def share (e : Expr) : M Expr := do
  (← read).modifyGet fun st => match st.small.get? e with
    | some x => (x, st)
    | none => (e, { st with small := st.small.insert e })

/-- An object may stand for values of several types. -/
def fits (e ty : Expr) : M Bool := do
  let t ← match e.getAppFn with
    | .const c us => match (← getEnv).find? c with
      | some (.ctorInfo k) => pure (mkAppN (.const k.induct us) (e.getAppArgs.extract 0 k.numParams))
      | _ => inferType e
    | _ => inferType e
  if t == ty then return true
  if let some b := (← (← read).get).same[(t, ty)]? then return b
  let b ← isDefEq t ty
  (← read).modify fun st => { st with same := st.same.insert (t, ty) b }
  return b

/-- A field that is a proof: the variable that stands for it and the projections that lead to it. -/
structure Hole where
  var : Expr
  path : Expr → Expr

/-- The term and its number of nodes.  `path` leads from the whole value to this part, as long as
only structures have been entered; proofs in such places become holes. -/
unsafe def quoteAux (ty : Expr) (o : Obj) (path : Option (Expr → Expr)) : StateRefT (Array Hole) M (Expr × Nat) := do
  let ty ← if ty.getAppFn.isConst && (← getEnv).find? ty.getAppFn.constName! matches some (.inductInfo _) then pure ty
    else whnfD ty
  if let some e ← builtin? ty o then return (← share e, 1)
  let s ← shapeOf ty
  -- follow the last field as long as it has the same type
  let mut spine : Array (Obj × Expr × Nat × Bool) := #[]
  let mut cur := o
  let mut tail : Option (Expr × Nat) := none
  repeat
    if let some r ← known? cur then
      if ← fits r.1 ty then tail := some r; break
    let (k, fs) := s.split cur
    let (f, t) := s.ctors[k]!
    let mut e := f
    let mut t := t
    let mut n := 1
    let mut j := 0
    let mut i := 0
    let mut next : Option Obj := none
    let mut closed := true
    while t.isForall do
      let d := t.bindingDomain!
      let p : Option (Expr → Expr) := if s.ctors.size = 1 then path.map fun g => fun r => Expr.proj ty.getAppFn.constName! i (g r) else none
      if ← isErased d then
        let some p := p | throwError "a proof or type inside {ty}"
        let v ← mkFreshExprMVar d
        modify (·.push ⟨v, p⟩)
        e := mkApp e v; t := t.bindingBody!.instantiate1 v; closed := false
      else if !t.bindingBody!.isForall && d == ty then
        next := some fs[j]!
        t := t.bindingBody!
      else
        let before := (← get).size
        let (x, m) ← quoteAux d fs[j]! p
        if (← get).size != before then closed := false
        e := mkApp e x; n := n + m; j := j + 1
        if n ≤ 3 && closed && !x.isConst then e ← share e
        t := if t.bindingBody!.hasLooseBVars then t.bindingBody!.instantiate1 x else t.bindingBody!
      i := i + 1
    spine := spine.push (cur, e, n, closed)
    match next with
    | some x => cur := x
    | none => break
  let mut acc := tail
  for (x, e, n, closed) in spine.reverse do
    let (e, n) := match acc with
      | some (r, m) => (mkApp e r, n + m)
      | none => (e, n)
    let (e, n) ← if closed && n ≥ 300 then do
        let c ← addPlain (← freshName "part") ty e
        (← readThe (IO.Ref Store)).modify fun st => { st with values := st.values.insert c.constName! x }
        pure (c, 1)
      else pure (e, n)
    if closed then remember x e n
    acc := some (e, n)
  return acc.get!

unsafe def quoteValue (ty : Expr) (o : Obj) : M (Expr × Array Hole) := do
  let ((e, _), hs) ← (quoteAux ty o (some id)).run #[]
  return (e, hs)

/-- A constant, a literal, a constructor with arguments, or a field of a constant. -/
def plainTerm (env : Environment) (a : Expr) : Bool :=
  a.isConst || a.isLit || match a.getAppFn with
    | .const k _ => env.find? k matches some (.ctorInfo _) || k == ``BitVec.ofNat || k == ``OfNat.ofNat ||
        env.isProjectionFn k && a.appArg!.isConst
    | _ => false

/-- Takes note of the parts of a value that is written out already as the term `e`. -/
unsafe def align (e : Expr) (o : Obj) : M Unit := do
  let mut todo := #[(e, o)]
  while !todo.isEmpty do
    let (e, o) := todo.back!
    todo := todo.pop
    if isBoxed o then continue
    let env ← getEnv
    let mut v := e
    repeat
      let .const c [] := v | break
      let some (.defnInfo d) := env.find? c | break
      v := d.value
    let .const c us := v.getAppFn | continue
    let some (.ctorInfo k) := env.find? c | continue
    if v.getAppNumArgs != k.numParams + k.numFields || [``Nat, ``Int, ``BitVec, ``String].contains k.induct then continue
    if (← known? o).isSome then continue
    let args := v.getAppArgs
    let s ← shapeOf (mkAppN (mkConst k.induct us) (args.extract 0 k.numParams))
    let (i, fs) := s.split o
    unless i == k.cidx && fs.size == k.numFields do continue
    if (args.extract k.numParams).all (plainTerm env) then remember o e (if e.isConst then 1 else 4)
    if let .const c _ := e then
      if isNoncomputable env c then (← readThe (IO.Ref Store)).modify fun st => { st with values := st.values.insert c o }
    for j in [0:fs.size] do todo := todo.push (args[k.numParams + j]!, fs[j]!)

def pick (a : Array NonScalar) (i : Nat) : NonScalar := a[i]!

/-- A measure of work done: allocations, so that evaluations are cut alike on every machine. -/
def effort : BaseIO Nat := return (← IO.getNumHeartbeats) * 5 / 4

/-- Effort of the compiled code in the last call of `evalObj`. -/
initialize lastCost : IO.Ref Nat ← IO.mkRef 0

/-- For a term that is only compiled: its proofs do not fit values that were replaced. -/
def eraseProofs (e : Expr) : MetaM Expr :=
  transform e (post := fun e => do
    unless e.isApp && e.getAppFn.isConst do return .done e
    let mut t ← inferType e.getAppFn
    let mut r := e.getAppFn
    for a in e.getAppArgs do
      let .forallE _ d b _ ← whnfD t | return .done e
      let a ← if ← isProp d then pure (mkApp (mkConst ``lcProof) d) else pure a
      r := mkApp r a
      t := b.instantiate1 a
    return .done r)

/-- Values of types that can be written out. -/
def isData (t : Expr) : MetaM Bool := do
  if ← isErased t then return false
  if (← isClass? t).isSome then return false
  return !(← whnfD t).isForall

/-- Functions whose applications to values stand for values that cannot be written out. -/
initialize valueHeads : IO.Ref NameSet ← IO.mkRef {}

initialize plainCache : IO.Ref (NameMap Bool) ← IO.mkRef {}

/-- A numeral of `Nat` or (`true`) of `Int`, with the instance of the library. -/
def numeral? (e : Expr) : Option (Bool × Nat) := do
  let (``OfNat.ofNat, #[.const t _, l, i]) := e.consumeMData.getAppFnArgs | none
  let .lit (.natVal n) := l.consumeMData | none
  let i := i.consumeMData
  guard (i.isApp && i.appArg!.consumeMData == .lit (.natVal n))
  if t == ``Nat && i.appFn!.isConstOf ``instOfNatNat then some (false, n) else if t == ``Int && i.appFn!.isConstOf ``instOfNat then some (true, n) else none

/-- A negative integer, as `toExpr` writes it. -/
def negative? (e : Expr) : Option Nat := do
  let (``Neg.neg, #[.const ``Int _, .const ``Int.instNegInt _, x]) := e.getAppFnArgs | none
  let (true, n) ← numeral? x | none
  return n

/-- The definition consists of constructors, literals and fields of such definitions. -/
def writtenOut (d : DefinitionVal) : MetaM Bool := do
  if let some b := (← plainCache.get).find? d.name then return b
  let env ← getEnv
  let mut todo := #[d.value]
  let mut seen : NameSet := {}
  let mut ok := true
  while ok && !todo.isEmpty do
    let e := todo.back!
    todo := todo.pop
    if e.isLit then continue
    if let .const c _ := e.getAppFn then
      if c == ``OfNat.ofNat && e.getAppNumArgs == 3 && e.appFn!.appArg!.isLit || (negative? e).isSome then continue
      if c == ``BitVec.ofNat || c == ``OfNat.ofNat || c == ``List.append || (`_kernel).isPrefixOf c || (← valueHeads.get).contains c then
        todo := todo ++ e.getAppArgs; continue
      match env.find? c with
      | some (.ctorInfo k) => todo := todo ++ e.getAppArgs.extract k.numParams; continue
      | some (.defnInfo v) =>
        if env.isProjectionFn c && e.isApp && e.appArg!.isConst then todo := todo.push e.appArg!; continue
        if e.isConst && (← isData v.type) then
          match (← plainCache.get).find? c with
          | some b => ok := b
          | none => unless seen.contains c do seen := seen.insert c; todo := todo.push v.value
          continue
      | _ => pure ()
    ok := !(← isData (← inferType e))
  plainCache.modify fun m => (if ok then seen.foldl (·.insert · true) m else m).insert d.name ok
  return ok

/-- The namespaces whose definitions are searched for long data and for searches; a project adds its own. -/
initialize ours : IO.Ref (List Name) ← IO.mkRef [`Isa]
/-- The namespaces whose recursive functions are not evaluated at once. -/
initialize stepwise : IO.Ref (List Name) ← IO.mkRef []

initialize hidden : IO.Ref (NameMap Bool) ← IO.mkRef {}

/-- Long data, or a function that names such data.  The interpreter would build them anew in each evaluation. -/
partial def hides (c : Name) : MetaM Bool := do
  unless (← ours.get).any (·.isPrefixOf (privateToUserName c)) do return false
  if let some b := (← hidden.get).find? c then return b
  hidden.modify (·.insert c false)
  let some (.defnInfo d) := (← getEnv).find? c | return false
  if (← isErased d.type) || (← getEnv).contains (c ++ `table) then return false      -- a search keeps its code
  let b ← pure (!d.type.isForall && (← d.value.numObjs) > 400) <||> d.value.getUsedConstants.anyM fun x =>
    pure ((`_kernel).isPrefixOf x && !d.type.isForall) <||> hides x
  hidden.modify (·.insert c b)
  return b

/-- The term with such functions unfolded, where they are short and not recursive. -/
partial def expose (e : Expr) : MetaM Expr := do
  let mut m : NameMap DefinitionVal := {}
  for c in e.getUsedConstants do
    if ← hides c then
      let d ← getConstInfoDefn c
      if (← whnfD d.type).isForall && !(← isRecursiveDefinition c) && !isNoncomputable (← getEnv) c && (← d.value.numObjs) < 600 &&
          (Compiler.getImplementedBy? (← getEnv) c).isNone then
        m := m.insert c { d with value := ← expose d.value }
  if m.isEmpty then return e
  return e.replace fun      -- not reduced, so that arguments are evaluated once
    | .const c us => (m.find? c).map fun d => d.value.instantiateLevelParams d.levelParams us
    | _ => none

/-- Options for terms that are only compiled and run. -/
initialize forRunning : IO.Ref (Options → Options) ← IO.mkRef id

unsafe def evalObj (ty e : Expr) : M Obj := do
  let e ← expose e
  let vals := (← (← readThe (IO.Ref Store)).get).values
  let cs := e.getUsedConstants.filter vals.contains
  let obj := mkConst ``NonScalar
  let arr := mkApp (mkConst ``Array [0]) obj
  let cast (a b x : Expr) : MetaM Expr := return mkApp3 (mkConst ``unsafeCast [← getLevel a, ← getLevel b]) a b x
  let build (cs : Array Name) : MetaM Expr := withLocalDeclD `a arr fun a => do
    let subs ← cs.mapIdxM fun i c => do cast obj (← getConstInfo c).type (mkApp2 (mkConst ``pick) a (mkRawNatLit i))
    let e := e.replace fun | .const c _ => (cs.idxOf? c).map (subs[·]!) | _ => none
    mkLambdaFVars #[a] (← cast ty obj e)
  let compile (f : Expr) : MetaM (Array Obj → Obj) := do      -- only run, so not checked
    withOptions (← forRunning.get) <| evalExpr (Array Obj → Obj) (← mkArrow arr obj) f (safety := .unsafe) (checkMeta := false)
  let (env, log) := (← getEnv, ← Core.getMessageLog)
  let g ← try compile (← build cs) catch _ =>
    setEnv env; Core.setMessageLog log
    let mut f ← eraseProofs (← build cs)
    let mut k := Array.range cs.size
    unless ← isTypeCorrect f do      -- constants that occur in types stay
      let inTypes ← IO.mkRef ty.getUsedConstants
      forEachExpr' e fun s => do
        if ← isType s then inTypes.modify (· ++ s.getUsedConstants); return false
        return true
      let l ← inTypes.get
      k := k.filter (!l.contains cs[·]!)
      f ← eraseProofs (← build (k.map (cs[·]!)))
    let g ← try compile f catch ex => throwError "{ex.toMessageData}, in{indentExpr e}"
    pure fun a => g (k.map fun i => pick a i)
  let h0 ← effort
  let o ← IO.lazyPure fun _ => g (cs.map fun c => (vals.find? c).get!)
  lastCost.set ((← effort) - h0)
  return o

/-- Defines a constant without code and remembers its value. -/
unsafe def addValue (name : Name) (ty e : Expr) (o : Obj) : M Expr := do
  let c ← addPlain name ty e
  (← readThe (IO.Ref Store)).modify fun st => { st with values := st.values.insert name o }
  remember o c 1
  return c

/-! ## Values from terms

Values of written-out constants are built from their terms, not computed again by compiled code: this costs little,
and every part of the value is then known as a term. -/

/-- Builds a value from the number of its constructor and its fields that exist at run time. -/
unsafe def mkMaker (ty : Expr) (s : Shape) : MetaM (Nat → Array Obj → Obj) := do
  let obj := mkConst ``NonScalar
  let arr := mkApp (mkConst ``Array [0]) obj
  let tyLevel ← getLevel ty
  let e ← withLocalDeclD `k (mkConst ``Nat) fun k => withLocalDeclD `a arr fun a => do
    let mut body := mkApp3 (mkConst ``unsafeCast [tyLevel, 1]) ty obj (← mkArbitrary ty)
    for i in [0:s.ctors.size] do
      let j := s.ctors.size - 1 - i
      let (f, t) := s.ctors[j]!
      let mut t := t
      let mut v := f
      let mut n := 0
      while t.isForall do
        let d := t.bindingDomain!
        let x ← if ← isErased d then
            if ← isProp d then pure (mkApp (mkConst ``lcProof) d) else mkArbitrary d
          else
            let x := mkApp3 (mkConst ``unsafeCast [1, ← getLevel d]) obj d (mkApp2 (mkConst ``pick) a (mkRawNatLit n))
            n := n + 1
            pure x
        v := mkApp v x
        t := t.bindingBody!.instantiate1 x
      let out := mkApp3 (mkConst ``unsafeCast [tyLevel, 1]) ty obj v
      body := mkApp4 (mkConst ``cond [1]) obj (mkApp2 (mkConst ``Nat.beq) k (mkRawNatLit j)) out body
    mkLambdaFVars #[k, a] body
  evalExpr (Nat → Array Obj → Obj) (← mkArrow (mkConst ``Nat) (← mkArrow arr obj)) e (safety := .unsafe) (checkMeta := false)
where
  mkArbitrary (t : Expr) : MetaM Expr := do
    if ← isProp t then return mkApp (mkConst ``lcProof) t
    return mkApp3 (mkConst ``unsafeCast [1, ← getLevel t]) (mkConst ``Unit) t (mkConst ``Unit.unit)

unsafe def makerOf (ty : Expr) : M (Nat → Array Obj → Obj) := do
  if let some f := (← (← readThe (IO.Ref Store)).get).makers[ty]? then return f
  let f ← mkMaker (← whnfD ty) (← shapeOf ty)
  (← readThe (IO.Ref Store)).modify fun st => { st with makers := st.makers.insert ty f }
  return f

/-- Projection functions of structures, as the number of the field among those that exist at run time. -/
unsafe def projField (s : Shape) (i : Nat) : Option Nat :=
  match s.kept[0]? with
  | some k => if k[i]?.getD false then some ((k.extract 0 i).filter id).size else none
  | none => none

mutual
/-- Evaluates the constants that occur in `e` once, and takes note of the parts of those that are written out. -/
unsafe def alignConsts (e : Expr) : M Unit := do
  let st ← readThe (IO.Ref Store)
  for c in (← expose e).getUsedConstants do
    if (← st.get).aligned.contains c then continue
    st.modify fun s => { s with aligned := s.aligned.insert c }
    let some (.defnInfo d) := (← getEnv).find? c | continue
    if !d.levelParams.isEmpty || d.type.isForall || !(← isData d.type) then continue
    if isNoncomputable (← getEnv) c && !(← st.get).values.contains c && !(← writtenOut d) then continue
    if (← st.get).values.contains c then continue
    if (← getEnv).contains (c ++ `_native.value) then      -- evaluated elsewhere: never as a part of something else
      let o ← constValue (c ++ `val)
      st.modify fun s => { s with values := s.values.insert c o, computed := s.computed.insert c 1000000000 }
    else if ← writtenOut d then
      discard <| constValue c
    else
      let (o, cost) ← compute d
      st.modify fun s => { s with values := s.values.insert c o, computed := s.computed.insert c cost }

/-- The value of a definition that is not written out, from the values of its constants if it is short, and the effort. -/
unsafe def compute (d : DefinitionVal) : M (Obj × Nat) := do
  if (← d.value.numObjs) < 1500 then
    alignConsts d.value
    let env ← getEnv
    let log ← Core.getMessageLog
    try
      let o ← evalObj d.type d.value
      let cs := (← (← readThe (IO.Ref Store)).get).computed
      return (o, (← expose d.value).getUsedConstants.foldl (fun n c => n + (cs.find? c).getD 0) (← lastCost.get))
    catch _ => setEnv env; Core.setMessageLog log
  let o ← evalObj d.type (mkConst d.name)
  return (o, ← lastCost.get)

/-- The value of a term made of constructors, literals and constants whose values are known or written out. -/
unsafe def unquote (e : Expr) : M Obj := do
  let e := e.consumeMData
  match e with
  | .lit (.natVal n) => return unsafeCast n
  | .lit (.strVal s) => return unsafeCast s
  | .const c [] => constValue c
  | _ =>
  let .const f us := e.getAppFn | evalObj (← inferType e) e
  let args := e.getAppArgs
  let env ← getEnv
  match env.find? f with
  | some (.ctorInfo k) =>
    if args.size != k.numParams + k.numFields then return ← evalObj (← inferType e) e
    match k.induct with
    | ``Nat => return ← evalObj (mkConst ``Nat) e
    | ``Int =>
      let n : Nat := unsafeCast (← unquote args[0]!)
      return unsafeCast (if f == ``Int.ofNat then Int.ofNat n else Int.negSucc n)
    | _ => pure ()
    if let some o := (← (← readThe (IO.Ref Store)).get).built[ptrAddrUnsafe e]? then return o
    let ty := mkAppN (mkConst k.induct us) (args.extract 0 k.numParams)
    let s ← shapeOf ty
    let make ← makerOf ty
    -- the spine of the last field, as long as it has the same type
    let mut spine : Array (Expr × Nat × Array Obj) := #[]
    let mut cur := e
    let mut tail : Option Obj := none
    repeat
      if let .const c [] := cur then tail := some (← constValue c); break
      let .const g _ := cur.getAppFn | tail := some (← unquote cur); break
      let some (.ctorInfo j) := env.find? g | tail := some (← unquote cur); break
      if j.induct != k.induct || cur.getAppNumArgs != j.numParams + j.numFields then tail := some (← unquote cur); break
      let fs := cur.getAppArgs.extract j.numParams
      let kept := s.kept[j.cidx]!
      let last := s.tail[j.cidx]!
      let rec_ := last.isSome
      let mut objs := #[]
      for i in [0:fs.size] do
        if !kept[i]! then continue
        if rec_ && some i == last then continue
        objs := objs.push (← unquote fs[i]!)
      spine := spine.push (cur, j.cidx, objs)
      if !rec_ then break
      cur := fs[last.get!]!
    let mut acc := tail
    for (x, i, objs) in spine.reverse do
      let o := make i (match acc with | some t => objs.push t | none => objs)
      remember o x (if x.isConst then 1 else 4)
      acc := some o
    if spine.size == 1 then (← readThe (IO.Ref Store)).modify fun st => { st with built := st.built.insert (ptrAddrUnsafe e) acc.get!, terms := st.terms.push e }
    return acc.get!
  | _ =>
    if f == ``BitVec.ofNat && args.size == 2 then
      if let (.lit (.natVal w), .lit (.natVal n)) := (args[0]!.consumeMData, args[1]!.consumeMData) then return unsafeCast (n % 2 ^ w)
    if let some (int, n) := numeral? e then return if int then unsafeCast (Int.ofNat n) else unsafeCast n
    if let some n := negative? e then return unsafeCast (-(Int.ofNat n))
    if let some p := env.getProjectionFnInfo? f then
      if !p.fromClass && args.size == p.numParams + 1 then
        let ty ← whnfD (← inferType args.back!)
        let s ← shapeOf ty
        if let some i := projField s p.i then
          let (_, fs) := s.split (← unquote args.back!)
          if let some o := fs[i]? then return o
    if f == ``List.append && args.size == 3 then
      let a : List Obj := unsafeCast (← unquote args[1]!)
      let b : List Obj := unsafeCast (← unquote args[2]!)
      return unsafeCast (a ++ b)
    if f == ``Thunk.mk && args.size == 2 then
      let b := args[1]!.beta #[mkConst ``Unit.unit]
      return unsafeCast (Thunk.pure (← unquote b))
    alignConsts e
    let o ← evalObj (← inferType e) e
    if (← valueHeads.get).contains f then remember o e 10
    return o

/-- The value of a constant: known, built from its term if that is written out, or else computed. -/
unsafe def constValue (c : Name) : M Obj := do
  let st ← readThe (IO.Ref Store)
  if let some o := (← st.get).values.find? c then return o
  if let some (.ctorInfo k) := (← getEnv).find? c then
    if k.numParams + k.numFields == 0 then return unsafeCast k.cidx
  let some (.defnInfo d) := (← getEnv).find? c | evalObj (← inferType (mkConst c)) (mkConst c)
  let o ← if ← writtenOut d then unquote d.value else (·.1) <$> compute d
  st.modify fun s => { s with values := s.values.insert c o }
  remember o (mkConst c) 1
  return o
end

end Isa.Kernel
