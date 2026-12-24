import Isa.Kernelize
/-!
# Closed alternatives

The kernel replaces variables in the whole body of a function when it is called, alternatives that are not taken included,
and again in what is left after each match.  `close_matches f` defines `f.c`, a copy of the kernelized `f` and of what it calls
in which the alternatives of a match have no free variables: these are passed as arguments after the value that is
matched, so that only the alternative that is taken is visited, once.  It proves `f.c_eq : f.c = f`; the kernel checks each
equation, nothing here is trusted.
-/
open Lean Meta Elab

namespace Isa.Kernel.Close
open Isa.Kernelize

/-- A match is closed if its alternatives have more nodes with variables than this many for each variable, and this many more. -/
initialize weights : IO.Ref (Nat × Nat) ← IO.mkRef (1, 4)

initialize structs : IO.Ref Bool ← IO.mkRef true

/-- Structures whose fields are to be taken out where they are matched. -/
def strict : List Name := [`Isa.Sym.Use, `Isa.Contract]

def isSite : Name → Bool
  | .str _ s => s.startsWith "kmatch_"
  | _ => false

def isCopy : Name → Bool
  | .str _ "k" => true
  | _ => false

/-- The kernel accepts the declarations within a number of allocations (no clock, so that builds repeat). -/
def accepts (ds : List Declaration) : MetaM Bool := do
  let mut env := (← getEnv).toKernelEnv
  for d in ds do
    let h ← IO.getNumHeartbeats
    IO.setNumHeartbeats 0
    let r := env.addDeclCore 60000000 4000 d none
    let ok := r matches .ok _
    IO.setNumHeartbeats h
    match r with
    | .ok e => env := e
    | .error _ => pure ()
    unless ok do return false
  return true

/-- The name under which the copy of `c` and its equation stand: below the scope of copies made on demand, if there is one. -/
def home (c : Name) : MetaM Name := do
  if (← getEnv).contains (c ++ `c_eq) then return c else inScope c

def fresh (owner : Name) : MetaM Name := do
  let owner ← inScope owner
  let env ← getEnv
  let mut i := 1
  while env.contains (owner ++ Name.mkSimple s!"kmatch_{i}") do i := i + 1
  return owner ++ Name.mkSimple s!"kmatch_{i}"

/-- The match `c.{us} params motive minors` as a definition over the value and the free variables, with its closed form. -/
def site (owner : Name) (r : RecursorVal) (us : List Level) (params : Array Expr) (motive : Expr) (minors : Array Expr)
    (major : Expr) : MetaM (Option Expr) := do
  let xs ← freeVars (motive :: minors.toList)
  let (a, b) ← weights.get
  if xs.isEmpty || (minors.foldl (fun n m => n + openSize m) 0) ≤ a * xs.size + b then return none
  -- the numbers of binders of the alternatives; a hypothesis of induction under binders is not handled
  let some sizes ← forallBoundedTelescope r.type (some (r.numParams + 1 + r.numMinors)) (fun ys _ => do
      let tys ← (ys.extract (r.numParams + 1)).mapM inferType
      let ok := (tys.zip r.rules.toArray).all fun (t, rule) => plain t rule.nfields
      return if ok then some (tys.map (count · 0)) else none) | return none
  let ty := mkAppN (.const r.getMajorInduct us.tail) params
  withLocalDeclD `t ty fun t => do
  let res := motive.beta #[t]
  let type ← mkForallFVars (#[t] ++ xs) res
  let old ← mkLambdaFVars (#[t] ++ xs) (mkAppN (.const r.name us) (params ++ #[motive] ++ minors ++ #[t]))
  let motive' ← mkLambdaFVars #[t] (← mkForallFVars xs res)
  let u ← getLevel (← mkForallFVars xs res)
  let head := mkAppN (.const r.name (u :: us.tail)) (params.push motive')
  -- the alternatives, with the variables after the fields
  let mut cur := head
  for rule in r.rules, m in minors, size in sizes do
    let dom := (← whnfD (← inferType cur)).bindingDomain!
    let m' ← parts dom size rule.nfields fun fs ihs =>
      mkLambdaFVars (fs ++ ihs ++ xs) (m.beta (fs ++ ihs.map (mkAppN · xs))).headBeta
    cur := mkApp cur m'
  let ls := (collectLevelParams (collectLevelParams (collectLevelParams {} type) old) cur).params.toList
  let name ← fresh owner
  let env ← getEnv
  let defn (n : Name) (value : Expr) := Declaration.defnDecl
    { name := n, levelParams := ls, type, value, safety := .safe, hints := .regular (getMaxHeight env value + 1) }
  unless ← accepts [defn name old, defn (name ++ `d) cur] do return none
  define name ls type old
  define (name ++ `d) ls type cur
  let (o, n) := (Expr.const name (ls.map .param), Expr.const (name ++ `d) (ls.map .param))
  let fTy ← mkForallFVars xs res
  let stmt ← mkLambdaFVars #[t] (mkApp3 (.const ``Eq [u]) fTy (mkApp n t) (mkApp o t))
  let mut prf := mkAppN (.const r.name (.zero :: us.tail)) (params.push stmt)
  for rule in r.rules, m' in cur.getAppArgs.extract (params.size + 1), size in sizes do
    let step ← parts (← whnfD (← inferType prf)).bindingDomain! size rule.nfields fun fs ihs => do
      let mut l := mkAppN m' fs
      let mut rr := l
      let mut ty ← instantiateForall (← inferType m') fs
      let mut h := mkApp2 (.const ``Eq.refl [← getLevel ty]) ty l
      for ih in ihs do
        let some (α, a, b) := (← inferType ih).headBeta.eq? | throwError "close_matches: induction hypothesis"
        let β := ty.bindingBody!
        h := mkApp8 (.const ``congr [← getLevel α, ← getLevel β]) α β l rr a b h ih
        (l, rr, ty) := (mkApp l a, mkApp rr b, β)
      mkLambdaFVars (fs ++ ihs) h
    prf := mkApp prf step
  prf ← mkFunExt (← mkLambdaFVars #[t] (mkApp prf t))
  let thm := Declaration.thmDecl
    { name := name ++ `d_eq, levelParams := ls, type := mkApp3 (.const ``Eq [← getLevel type]) type n o, value := prf }
  unless ← accepts [thm] do setEnv env; return none
  addDecl thm
  return mkAppN (mkApp o major) xs
where
  /-- the fields and the induction hypotheses of an alternative -/
  parts {α} (dom : Expr) (n nf : Nat) (k : Array Expr → Array Expr → MetaM α) : MetaM α :=
    forallBoundedTelescope dom (some n) fun ys _ => k (ys.extract 0 nf) (ys.extract nf)
  plain : Expr → Nat → Bool
    | .forallE _ _ b _, n + 1 => plain b n
    | .forallE _ t b _, 0 => !t.isForall && plain b 0
    | _, _ => true
  count : Expr → Nat → Nat
    | .forallE _ _ b _, n => count b (n + 1)
    | _, n => n

partial def conv (owner : Name) (e : Expr) : MetaM Expr := do
  let arg (a : Expr) : MetaM Expr := do if ← erased a then pure a else conv owner a
  match e with
  | .mdata _ b => conv owner b
  | .lam n t b bi => withLocalDecl n bi t fun x => do mkLambdaFVars #[x] (← arg (b.instantiate1 x))
  | .letE n t v b _ =>
    unless ← withTransparency .all (isTypeCorrect (.lam n t b .default)) do return ← conv owner (b.instantiate1 v)
    let v ← arg v
    withLocalDeclD n t fun x => do
      let b ← arg (b.instantiate1 x)
      let xs := (← freeVars [b, t]).filter (· != x)
      if openSize b ≤ xs.size + 4 then return .letE n t v (b.abstract #[x]) true
      return mkAppN (← mkLambdaFVars (xs.push x) b) (xs.push v)
  | .proj s i b => return .proj s i (← conv owner b)
  | .app .. =>
    let (f, args) := (e.getAppFn, e.getAppArgs)
    let .const c us := f | return mkAppN (← conv owner f) (← args.mapM arg)
    let env ← getEnv
    match env.find? c with
    | some (.defnInfo d) =>
      if isAlt c.getPrefix && isCopy c then
        return ← conv owner ((d.value.instantiateLevelParams d.levelParams us).beta args)
      if let some p := env.getProjectionFnInfo? c then
        if !p.fromClass && args.size > p.numParams then
          return ← conv owner (mkAppN (.proj p.ctorName.getPrefix p.i args[p.numParams]!) (args.extract (p.numParams + 1)))
      return mkAppN f (← args.mapM arg)
    | some (.recInfo r) =>
      let i := r.getMajorIdx
      let first := r.numParams + r.numMotives
      let args' ← args.mapIdxM fun j a => do
        if first ≤ j && j < first + r.numMinors then
          -- alternatives that are lifted definitions, applied to fewer arguments than they take
          conv owner (← etaAlt a)
        else arg a
      let ind ← getConstInfoInduct r.getMajorInduct
      -- a match on a structure takes its fields by projections, which cost the kernel nothing
      if i < args.size && isStructure env ind.name && r.numIndices == 0 && r.numMotives == 1 && !ind.isRec && (← structs.get) && !strict.contains ind.name && !(← isProp (← inferType args[i]!)) &&
          r.levelParams.length == ind.levelParams.length + 1 then
        if let [rule] := r.rules then
          let m ← etaAlt args[first]!
          let ty ← inferType args[i]!
          let body := (m.beta ((List.range rule.nfields).toArray.map fun j => .proj ind.name j (.bvar 0)))
          let e' := if args[i]!.isFVar then body.instantiate1 args[i]! else .letE `s ty args[i]! body true
          if args[i]!.isFVar || (← withTransparency .all (isTypeCorrect (.lam `s ty body .default))) then
            return mkAppN (← conv owner e') (← (args.extract (i + 1)).mapM arg)
      if i < args.size && r.numMotives == 1 && r.numIndices == 0 && r.levelParams.length == ind.levelParams.length + 1 &&
          (args.extract 0 r.numParams).all (!·.hasFVar) then
        if let some s ← site owner r us (args.extract 0 r.numParams) args'[r.numParams]! (args'.extract first (first + r.numMinors)) args'[i]! then
          return mkAppN s (args'.extract (i + 1))
      return mkAppN f args'
    | _ => return mkAppN f (← args.mapM arg)
  | _ => return e
where
  etaAlt (a : Expr) : MetaM Expr := do
    let .const c us := a.getAppFn | return a
    unless isAlt c.getPrefix && isCopy c do return a
    let d ← getConstInfoDefn c
    return (d.value.instantiateLevelParams d.levelParams us).beta a.getAppArgs

/-- The definitions called in the computational part of a term that have a closed copy or get one. -/
partial def callees (e : Expr) : MetaM (Array Expr) := do
  let r ← IO.mkRef (#[] : Array Expr)
  let env ← getEnv
  let rec visit (e : Expr) : MetaM Unit := do
    if ← erased e then return
    match e with
    | .lam n t b bi => withLocalDecl n bi t fun x => visit (b.instantiate1 x)
    | .letE n t v b _ => visit v; withLetDecl n t v fun x => visit (b.instantiate1 x)
    | .mdata _ b | .proj _ _ b => visit b
    | .app .. | .const .. =>
      let f := e.getAppFn
      if let .const c _ := f then
        if env.find? c matches some (.defnInfo _) && (isCopy c || isSite c || env.contains (c ++ `c_eq) || env.contains (← eqName c)) &&
          !(← r.get).contains f then r.modify (·.push f)
      else visit f
      e.getAppArgs.forM visit
    | _ => pure ()
  visit e
  r.get

mutual
/-- The closed copy of a constant and the proof that it is the constant. -/
partial def copyOf (g : Expr) : MetaM (Expr × Expr) := do
  let .const c us := g | unreachable!
  let b ← home c
  if (← getEnv).contains (b ++ `c_eq) then return (.const (b ++ `c) us, .const (b ++ `c_eq) us)
  if isSite c then
    close (c ++ `d) false
    return (.const (c ++ `d ++ `c) us, ← mkEqTrans (.const (c ++ `d ++ `c_eq) us) (.const (c ++ `d_eq) us))
  if !isCopy c then
    let (k, h) ← copyOf (.const (← kName c) us)
    return (k, ← mkEqTrans h (.const (← eqName c) us))
  close c true
  return (.const (b ++ `c) us, .const (b ++ `c_eq) us)

partial def close (c : Name) (convert : Bool) : MetaM Unit := do
  let b ← home c
  if (← getEnv).contains (b ++ `c_eq) then return
  let d ← getConstInfoDefn c
  let body ← if convert then instantiateMVars (← conv c d.value) else pure d.value
  let all ← callees body
  let abstractable (cs : Array Expr) : MetaM Bool := do
    accepts [.defnDecl { name := `_close_test, levelParams := d.levelParams, type := ← arrows cs.toList d.type
                         value := ← abstractConsts body cs, hints := .opaque, safety := .safe }]
  let mut cs := all
  unless ← abstractable cs do
    cs := #[]
    for g in all do
      if ← abstractable (cs.push g) then cs := cs.push g
  let ks ← cs.mapM copyOf
  let t ← abstractConsts body cs
  let env ← getEnv
  -- the closed form of a match stands where the match is
  let value := (t.beta (ks.map (·.1))).replace fun e => match e with
    | .const n us => if isSite n.getPrefix.getPrefix then (env.find? n).map (·.instantiateValueLevelParams! us) else none
    | _ => none
  -- a match on which a proof depends stays as it was
  let value ← Core.transform value (pre := fun e => do
    let .const n us := e.getAppFn | return .continue
    unless isSite n do return .continue
    return .visit (((← getConstInfo n).instantiateValueLevelParams! us).beta e.getAppArgs))
  let us := d.levelParams.map Level.param
  let τ ← arrows cs.toList d.type
  let mut prf := mkApp2 (.const ``Eq.refl [← getLevel τ]) τ t
  let mut l := t
  let mut r := t
  for i in [0:cs.size] do
    let g := cs[i]!
    let α ← inferType g
    let β ← arrows (cs.toList.drop (i + 1)) d.type
    prf := mkApp8 (.const ``congr [← getLevel α, ← getLevel β]) α β l r ks[i]!.1 g prf ks[i]!.2
    l := mkApp l ks[i]!.1
    r := mkApp r g
  let decls (value prf : Expr) : MetaM (List Declaration) := return [
    .defnDecl { name := b ++ `c, levelParams := d.levelParams, type := d.type, value, safety := .safe
                hints := .regular (getMaxHeight (← getEnv) value + 1) },
    .thmDecl { name := b ++ `c_eq, levelParams := d.levelParams, value := prf
               type := mkApp3 (.const ``Eq [← getLevel d.type]) d.type (.const (b ++ `c) us) (.const c us) }]
  let ds ← decls value prf
  let ds ← if ← accepts ds then pure ds else
    logInfo m!"close_matches: {c} is left as it is"
    decls d.value (mkApp2 (.const ``Eq.refl [← getLevel d.type]) d.type (.const c us))
  for x in ds do addDecl x
  modifyEnv (addNoncomputable · (b ++ `c))
end

elab "close_matches " f:ident : command => Command.liftTermElabM do
  withTheReader Core.Context ({ · with maxHeartbeats := 0 }) <| close (← realizeGlobalConstNoOverloadWithInfo f) true

/-- `close_matches f.k by g a ..`: the closed copy of `f.k` is made from `g`, where `f` is `g a ..` by definition or by the
equation after `using`. -/
syntax (name := closeBy) "close_matches " ident " by " ident (ppSpace colGt ident)* (" using " ident)? : command

@[command_elab closeBy] def elabCloseBy : Command.CommandElab := fun stx => Command.liftTermElabM do
  let (f, g, as) := (stx[1], stx[3], stx[4].getArgs)
  let eq := if stx[5].isNone then none else some stx[5][1]
  withTheReader Core.Context ({ · with maxHeartbeats := 0 }) do
  let (f, g) := (← realizeGlobalConstNoOverloadWithInfo f, ← realizeGlobalConstNoOverloadWithInfo g)
  let as ← as.mapM fun a => return mkConst (← realizeGlobalConstNoOverloadWithInfo a)
  Isa.Kernelize.kernelize g
  close (g ++ `k) true
  let d ← getConstInfoDefn (g ++ `k ++ `c)
  define (f ++ `c) [] (← getConstInfo f).type (d.value.beta as)
  let mut h ← mkEqTrans (mkConst (g ++ `k ++ `c_eq)) (mkConst (g ++ `k_eq))
  for a in as do h ← mkCongrFun h a
  let back ← mkEqSymm (mkConst (f.getPrefix ++ `k_eq))
  let back ← match eq with
    | some e => mkEqTrans (mkConst (← realizeGlobalConstNoOverloadWithInfo e)) back
    | none => mkExpectedTypeHint back (← mkEq (mkAppN (mkConst g) as) (mkConst f))
  let prf ← mkEqTrans h back
  addDecl <| .thmDecl { name := f ++ `c_eq, levelParams := [], type := ← mkEq (mkConst (f ++ `c)) (mkConst f), value := prf }

end Isa.Kernel.Close
