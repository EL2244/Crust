import Lean

/-! # Copying proofs to circuits with extra gates

The command `lift_to_extra_gates` copies theorems about ordinary circuits, with all that they rest on, so that the copies
speak of circuits with extra gates `G`. Every occurrence of a circuit has a *mode*: it stays plain, or it gets the gates.
The copy of `X` is called `P.m….X`, where the prefix `P` is given to the command and each digit is the mode of one
occurrence in `X`, 1 for the gates. The notions that look inside a circuit are not copied. They have versions written by
hand, in the namespaces `ExtraGates` and `WithGates`.

* **Pass 1** is a search. It puts a variable for the mode at every occurrence and collects the constraints between the
  variables. Its drafts are not type-checked, they live in a scratch environment, and that environment is thrown away.
* **Pass 2** chooses the modes, proves each step from plain circuits to circuits with gates by monotonicity, and hands
  every copy to `addDecl`, like any other definition or theorem. If the kernel rejects one, the command fails.

So a fault in this file can make the command fail or copy the wrong thing, but it cannot make a false theorem pass.
No statement of a paper mentions a copy. -/

open Lean Meta

namespace GateLifting

def gatesTy : Expr := mkConst `ExtraGates.Gates
def botE : Expr := mkConst `ExtraGates.noGates
def mv (i : Nat) : Expr := mkConst (Name.mkNum `MV i)
def isMV : Expr → Option Nat
  | .const (.num (.str .anonymous "MV") i) _ => some i
  | _ => none

inductive Var | co | contra | inv deriving BEq, Inhabited, Repr

/-- Result of pass 1 for one constant. Node 0 is "plain"; variable i is node i + 1. -/
structure Ann where
  orig : Name
  nSig : Nat
  nAll : Nat
  type : Expr
  value : Expr := default
  ctors : Array (Name × Expr) := #[]
  edges : Array (Nat × Nat × Name) := #[]
  scheme : Array (Nat × Nat) := #[]
  deriving Inhabited

structure St where
  manual : NameMap Name := {}          -- original ↦ hand-written
  nModes : NameMap Nat := {}           -- primed or hand-written name ↦ number of modes
  prim : NameMap Name := {}            -- original ↦ primed
  unprim : NameMap Name := {}          -- primed ↦ original
  ann : NameMap Ann := {}              -- by original name (inductive types carry their constructors)
  dep : NameSet := {}
  variance : NameMap (Array Var) := {}
  edges : Array (Expr × Expr × Name) := #[]
  rel : Std.HashMap Expr Bool := {}
  cache : Std.HashMap Expr (Expr × Expr) := {}
  relF : FVarIdSet := {}
  letF : FVarIdSet := {}
  anch : Array Expr := #[]
  seenU : Std.HashSet (Expr × Expr) := {}
  fresh : Nat := 0
  fuel : Nat := 0
  cur : Name := .anonymous
  pre : Name := .anonymous             -- prefix of the copies
  done : NameSet := {}                 -- pass 2: instances added
  inst : NameMap (Name × Array Bool) := {}  -- pass 2: instance ↦ original, modes

abbrev M := StateRefT St MetaM

def primitive (n : Name) : Bool := n == `WithGates.Pke.Circuit || n == `ExtraGates.HasOracleCircuit || n == `WithGates.SizeModel.Code.Comp || n == `WithGates.SizeModel.Code.PComp
def target (s : St) (c : Name) : Option Name := s.manual.find? c <|> s.prim.find? c

partial def relevant (e : Expr) : M Bool := do
  match e with
  | .const c _ => return (← get).dep.contains c
  | .fvar f => return (← get).relF.contains f
  | .bvar _ | .sort _ | .lit _ | .mvar _ => return false
  | _ =>
    if let some b := (← get).rel[e]? then return b
    let b ← match e with
      | .app f a => relevant f <||> relevant a
      | .lam _ t b _ | .forallE _ t b _ => relevant t <||> relevant b
      | .letE _ t v b _ => relevant t <||> relevant v <||> relevant b
      | .mdata _ x => relevant x
      | .proj s _ x => do if (← get).dep.contains s then pure true else relevant x
      | _ => pure false
    modify fun s => { s with rel := s.rel.insert e b }
    return b

def hasMode (e : Expr) : M Bool := do
  if e.hasExprMVar then return true
  let l := (← get).letF
  if e.hasFVar && !l.isEmpty && e.hasAnyFVar l.contains then return true
  return (e.find? fun x => x.isConstOf `ExtraGates.noGates).isSome

def modesOf (c : Name) : M Nat := return ((← get).nModes.find? c).getD 0

def eqMode (a b : Expr) : M Unit := do
  let a ← instantiateMVars a; let b ← instantiateMVars b
  if a == b then return
  if a.isMVar then a.mvarId!.assign b
  else if b.isMVar then b.mvarId!.assign a
def leMode (a b : Expr) (why : Name) : M Unit := modify fun s => { s with edges := s.edges.push (a, b, why) }

def strip (e : Expr) : Expr :=
  let e := e.consumeMData.headBeta
  if e.isAppOfArity `WithGates.projMark 3 then e.appArg!.consumeMData.headBeta else e

def height (c : Name) : MetaM Nat := do
  match (← getEnv).find? c with
  | some (.defnInfo d) => match d.hints with
    | .abbrev => return 100000
    | .regular h => return h.toNat + 1
    | .opaque => return 1
  | _ => return 0

/-- One step of unfolding on the side that is higher; none if both are stuck. -/
def step (S T : Expr) : MetaM (Option (Expr × Expr)) := do
  let S' ← whnfCore S; let T' ← whnfCore T
  if S' != S || T' != T then return some (S', T')
  let hs ← match S.getAppFn with | .const c _ => height c | _ => pure 0
  let ht ← match T.getAppFn with | .const c _ => height c | _ => pure 0
  let uS := do if hs > 0 then unfoldDefinition? S else pure none
  let uT := do if ht > 0 then unfoldDefinition? T else pure none
  if hs > ht then
    if let some x ← uS then return some (x, T)
    if let some y ← uT then return some (S, y)
  else if ht > hs then
    if let some y ← uT then return some (S, y)
    if let some x ← uS then return some (x, T)
  else
    match ← uS, ← uT with
    | some x, some y => return some (x, y)
    | some x, none => return some (x, T)
    | none, some y => return some (S, y)
    | none, none => pure ()
  -- stuck on a recursor or projection: full weak head normal form
  let S' ← whnf S; let T' ← whnf T
  if S' != S || T' != T then return some (S', T')
  return none

def tick : M Bool := do
  let f := (← get).fuel
  if f == 0 then return false
  modify fun s => { s with fuel := f - 1 }
  return true

def proofHead (e : Expr) : MetaM Bool := do
  match e.getAppFn with
  | .const c _ =>
    if c == `WithGates.anyCoe then return true
    match (← getEnv).find? c with
    | some (.thmInfo _) => return true
    | some (.opaqueInfo _) => return (c.getRoot == `P)
    | _ => return false
  | _ => return false

def anchored (S T : Expr) : M Bool := do
  let mut set : Std.HashSet Expr := {}
  for a in (← get).anch do set := set.insert (← instantiateMVars a)
  modify fun s => { s with anch := set.toArray }
  let free (e : Expr) := (e.find? fun x => x.isMVar && !set.contains x).isSome
  return !free S && !free T
def anchor (t : Expr) : M Unit := do
  let t ← instantiateMVars t
  if t.hasExprMVar && !(← isProp t) then
    let ms := (t.collectMVars {}).result
    modify fun s => { s with anch := s.anch ++ ms.map mkMVar }

/-- Align two terms that are equal after erasing modes, and identify their modes. False: no alignment found. -/
partial def unify (S T : Expr) : M Bool := do
  if (← get).seenU.contains (S, T) then return true
  let r ← core S T
  if r then modify fun s => { s with seenU := s.seenU.insert (S, T) }
  return r
where core (S T : Expr) : M Bool := do
  let S := strip (← instantiateMVars S); let T := strip (← instantiateMVars T)
  if S == T then return true
  if !(← hasMode S) && !(← hasMode T) then return true
  if !S.hasExprMVar && !T.hasExprMVar && (← get).letF.isEmpty then return true
  if !(← tick) then return false
  if (← proofHead S) || (← proofHead T) then return true
  let more0 : M Bool := do
    if ← isProof S then return true
    if (← get).fuel < 19700 && (← anchored S T) then return true
    match ← step S T with
    | some (S', T') => unify S' T'
    | none =>
      match S, T with
      | .lam n d b bi, _ => withLocalDecl n bi d fun x => unify (b.instantiate1 x) (mkApp T x)
      | _, .lam n d b bi => withLocalDecl n bi d fun x => unify (mkApp S x) (b.instantiate1 x)
      | _, _ =>
        -- eta for structures
        let env ← getEnv
        let eta (A B : Expr) : M (Option Bool) := do
          let .const c _ := A.getAppFn | return none
          let some (.ctorInfo ci) := env.find? c | return none
          if !isNonRecStructure env ci.induct || A.getAppNumArgs != ci.numParams + ci.numFields then return none
          let mut ok := true
          for i in [0:ci.numFields] do
            ok := (← unify (A.getArg! (ci.numParams + i)) (.proj ci.induct i B)) && ok
          return some ok
        if let some r ← eta S T then return r
        if let some r ← eta T S then return r
        return false
  let more : M Bool := try more0 catch _ => return false
  match S, T with
  | .lam n d b bi, .lam _ d' b' _ | .forallE n d b bi, .forallE _ d' b' _ =>
    let r ← unify d d'
    withLocalDecl n bi d fun x => return (← unify (b.instantiate1 x) (b'.instantiate1 x)) && r
  | .proj _ i a, .proj _ j b =>
    if i == j then
      let (S', T') ← try pure (← whnfCore S, ← whnfCore T) catch _ => pure (S, T)
      if S' != S || T' != T then unify S' T' else
      if ← unify a b then return true else more
    else more
  | _, _ =>
    let f := S.getAppFn; let g := T.getAppFn
    let same := match f, g with
      | .const c _, .const d _ => c == d
      | .fvar a, .fvar b => a == b
      | _, _ => false
    if S.getAppNumArgs == T.getAppNumArgs && (same || (f.isProj && g.isProj && S.isApp)) then
      let k ← match f with | .const c _ => modesOf c | _ => pure 0
      let as := S.getAppArgs; let bs := T.getAppArgs
      let mut ok := true
      if !same then ok ← unify f g
      for i in [0:as.size] do
        if i < k then eqMode as[i]! bs[i]! else ok := (← unify as[i]! bs[i]!) && ok
      if ok then return true else more
    else if (S.isMVar || S == botE) && (T.isMVar || T == botE) then eqMode S T; return true
    else more

def unify' (S T : Expr) : M Unit := do
  modify fun s => { s with fuel := 20000 }
  discard (unify S T)

def propStruct (c : Name) : MetaM (Option (InductiveVal × ConstructorVal)) := do
  let some (.inductInfo i) := (← getEnv).find? c | return none
  if i.isRec || i.numIndices != 0 || i.ctors.length != 1 then return none
  let some (.ctorInfo ci) := (← getEnv).find? i.ctors.head! | return none
  return some (i, ci)

mutual
/-- Record what makes S imply T. -/
partial def sub (S T : Expr) : M Bool := do
  let S := strip (← instantiateMVars S); let T := strip (← instantiateMVars T)
  if S == T then return true
  if !(← hasMode S) && !(← hasMode T) then return true
  if !(← tick) then return false
  let under (d p q : Expr) : M Bool := withLocalDeclD `x d fun x => sub (mkApp p x) (mkApp q x)
  match S, T with
  | .forallE n d b bi, .forallE _ d' b' _ =>
    let r ← if ((← hasMode d) || (← hasMode d')) && (← isProp d') then sub d' d else unify d d'
    withLocalDecl n bi d' fun x => return (← sub (b.instantiate1 x) (b'.instantiate1 x)) && r
  | _, _ =>
    match S.getAppFn, T.getAppFn with
    | .const c _, .const c' _ =>
      let as := S.getAppArgs; let bs := T.getAppArgs
      if c == c' && as.size == bs.size then
        let k ← modesOf c
        if (c == ``And || c == ``Or) && as.size == 2 then return (← sub as[0]! bs[0]!) && (← sub as[1]! bs[1]!)
        if c == ``Not && as.size == 1 then return ← sub bs[0]! as[0]!
        if c == ``Exists && as.size == 2 then
          let r ← unify as[0]! bs[0]!
          return (← under as[0]! as[1]! bs[1]!) && r
        if (c == `Filter.Eventually || c == `Filter.Frequently) && as.size == 3 then
          let r ← unify as[0]! bs[0]!
          let r' ← unify as[2]! bs[2]!
          return (← under as[0]! as[1]! bs[1]!) && r && r'
        if k > 0 && as.size ≥ k then
          let vs ← varianceOf c
          let mut ok := true
          for i in [k:as.size] do ok := (← unify as[i]! bs[i]!) && ok
          for i in [0:k] do
            match vs[i]! with
            | .co => leMode as[i]! bs[i]! .anonymous
            | .contra => leMode bs[i]! as[i]! .anonymous
            | .inv => eqMode as[i]! bs[i]!
          return ok
        if (← height c) == 0 then return ← unify S T
      go S T
    | _, _ => go S T
where go (S T : Expr) : M Bool := do
    match ← step S T with
    | some (S', T') => sub S' T'
    | none => unify S T

partial def varianceOf (c : Name) : M (Array Var) := do
  if let some v := (← get).variance.find? c then return v
  let k ← modesOf c
  let r ← if primitive c then pure #[Var.co] else do
    let ci ← getConstInfo c
    let inv := Array.replicate k Var.inv
    modify fun s => { s with variance := s.variance.insert c inv }
    let lv := ci.levelParams.map mkLevelParam
    let a ← (List.range k).toArray.mapM fun _ => mkFreshExprMVarAt {} {} gatesTy
    let b ← (List.range k).toArray.mapM fun _ => mkFreshExprMVarAt {} {} gatesTy
    let tyA ← instantiateForall ci.type a
    forallTelescopeReducing tyA fun xs res => do
      if !(← whnf res).isProp then return inv
      for x in xs do
        let t ← inferType x
        for i in [0:k] do
          if (t.find? (· == a[i]!)).isSome then b[i]!.mvarId!.assign a[i]!
      let oldE := (← get).edges; let oldF := (← get).fuel
      modify fun s => { s with edges := #[], fuel := 20000 }
      let ok ← match ci with
        | .defnInfo d => sub (d.value.beta (a ++ xs)) (d.value.beta (b ++ xs))
        | .inductInfo _ => do
          let some (_, ct) ← propStruct c | pure false
          let tA ← instantiateForall (ct.type.instantiateLevelParams ct.levelParams lv) (a ++ xs)
          let tB ← instantiateForall (ct.type.instantiateLevelParams ct.levelParams lv) (b ++ xs)
          forallTelescope tA fun fs _ => do
            let mut tB := tB; let mut ok := true
            for f in fs do
              let .forallE _ d bd _ := tB | return false
              let dA ← inferType f
              ok := (← if ← isProp dA then sub dA d else unify dA d) && ok
              tB := bd.instantiate1 f
            return ok
        | _ => pure false
      let es ← (← get).edges.mapM fun (x, y, _) => return (← instantiateMVars x, ← instantiateMVars y)
      modify fun s => { s with edges := oldE, fuel := oldF }
      if !ok then return inv
      let mut out := #[]
      for i in [0:k] do
        let x ← instantiateMVars a[i]!; let y ← instantiateMVars b[i]!
        let co := es.contains (x, y); let cn := es.contains (y, x)
        out := out.push (if x == y then Var.inv else if co && !cn then .co else if cn && !co then .contra else .inv)
      return out
  modify fun s => { s with variance := s.variance.insert c r }
  return r
end

def sub' (S T : Expr) : M Unit := do
  modify fun s => { s with fuel := 20000 }
  discard (sub S T)

/-- Fit a : S into a place of type A. -/
def fit (a S A : Expr) : M Expr := do
  let S ← instantiateMVars S; let A ← instantiateMVars A
  let hm := (← hasMode S) || (← hasMode A)
  if !hm && !(← hasMode a) then return a
  if ← isProp A then
    if S == A || !hm then return .mdata (KVMap.empty.setBool `pf true) a
    sub' S A
    return .mdata (KVMap.empty.setBool `pf true) (mkApp3 (mkConst `WithGates.anyCoe) S A a)
  else
    if hm then unify' S A
    return a

def toPi (t : Expr) : MetaM Expr := do
  let t := t.headBeta
  if t.isForall then return t
  let t ← whnfCore t
  if t.isForall then return t
  whnf t

partial def visit (e : Expr) : M (Expr × Expr) := do
  if !(← relevant e) then return (e, ← inferType e)
  if let some r := (← get).cache[e]? then return r
  let f0 := (← get).fresh
  let r ← match e with
    | .fvar _ => return (e, ← inferType e)
    | .mdata _ x => visit x
    | .const .. | .app .. => app e
    | .lam .. => binder e #[] true
    | .forallE .. => binder e #[] false
    | .letE n t v b _ =>
      let (t', _) ← visit t
      let (v0, tv) ← visit v
      let v' ← if ← relevant v then fit v0 tv t' else pure v0
      if ← isProp t' then
        withLocalDeclD n t' fun x => do
          if ← relevant t then modify fun s => { s with relF := s.relF.insert x.fvarId! }
          let (b', tb) ← visit (b.instantiate1 x)
          pure (mkApp (← mkLambdaFVars #[x] (← instantiateMVars b')) v', (← instantiateMVars tb).replaceFVar x v')
      else
        withLetDecl n t' v' fun x => do
          if (← relevant t) || (← relevant v) then
            modify fun s => { s with relF := s.relF.insert x.fvarId!, letF := s.letF.insert x.fvarId! }
          let (b', tb) ← visit (b.instantiate1 x)
          let b' ← instantiateMVars b'
          pure (.letE n t' v' (b'.abstract #[x]) false, (← instantiateMVars tb).replaceFVar x v')
    | .proj s i x =>
      let (x', tx) ← visit x
      if (← get).dep.contains s then
        let tx ← whnf tx
        let p := Expr.proj tx.getAppFn.constName! i x'
        let t ← inferType p
        let u ← getLevel t; let v ← getLevel tx
        pure (mkApp3 (mkConst `WithGates.projMark [u, v]) t tx p, t)
      else
        let p := Expr.proj s i x'
        pure (p, ← inferType p)
    | _ => throwError "visit {e}"
  -- types and predicates are not shared, so that equal texts can get different modes
  let rec endsInSort : Expr → Bool
    | .forallE _ _ b _ => endsInSort b
    | .sort u => u.isZero || !u.isNeverZero
    | .mdata _ x => endsInSort x
    | _ => false
  if !endsInSort r.2 || (← get).fresh == f0 then modify fun s => { s with cache := s.cache.insert e r }
  return r
where
  binder (e : Expr) (xs : Array Expr) (lam : Bool) : M (Expr × Expr) := do
    let go (n : Name) (t b : Expr) (bi : BinderInfo) : M (Expr × Expr) := do
      let t := t.instantiateRev xs
      let rl ← relevant t
      let t' ← if rl then (·.1) <$> visit t else pure t
      withLocalDecl n bi t' fun x => do
        if rl then modify fun s => { s with relF := s.relF.insert x.fvarId! }
        if rl then anchor t'
        binder b (xs.push x) lam
    match e, lam with
    | .lam n t b bi, true => go n t b bi
    | .forallE n t b bi, false => go n t b bi
    | _, _ =>
      let (b', tb) ← visit (e.instantiateRev xs)
      let bind (isLam : Bool) (b : Expr) : MetaM Expr := do
        let lctx ← getLCtx
        return if isLam then lctx.mkLambda xs b else lctx.mkForall xs b
      if lam then return (← bind true b', ← bind false tb)
      else
        let r ← bind false b'
        let tb ← whnf tb
        if tb.isProp then return (r, tb) else return (r, ← inferType r)
  app (e : Expr) : M (Expr × Expr) := do
    let f := e.getAppFn; let args := e.getAppArgs
    let (f', tf) ← match f with
      | .const c us =>
        let s ← get
        if s.dep.contains c then
          let some c' := target s c | throwError "no clone of {c}"
          let k ← modesOf c'
          let ms ← (List.range k).toArray.mapM fun _ => mkFreshExprMVarAt {} {} gatesTy
          modify fun s => { s with fresh := s.fresh + k }
          let o := match (← getEnv).find? c with
            | some (.ctorInfo i) => i.induct
            | some (.recInfo i) => i.getMajorInduct
            | _ => c
          if let some a := s.ann.find? o then
            for (x, y) in a.scheme do
              leMode (if x == 0 then botE else ms[x-1]!) (if y == 0 then botE else ms[y-1]!) c
          let ci ← getConstInfo c'
          pure (mkAppN (mkConst c' us) ms, ← instantiateForall (ci.type.instantiateLevelParams ci.levelParams us) ms)
        else pure (f, ← inferType f)
      | _ => visit f
    let mut t := tf; let mut j := 0; let mut out : Array Expr := #[]
    for i in [0:args.size] do
      if !t.isForall then
        t ← toPi (t.instantiateBetaRevRange j i out); j := i
      let .forallE _ d b _ := t | throwError "function expected in {(← get).cur}: {f'} : {t}"
      let a := args[i]!
      if ← relevant a then
        let (a', ta) ← visit a
        out := out.push (← fit a' ta (d.instantiateBetaRevRange j i out))
      else out := out.push a
      t := b
    return (mkAppN f' out, t.instantiateBetaRevRange j args.size out)

partial def collect (skipPf : Bool) (e : Expr) : StateM (Array MVarId × Std.HashSet Expr) Unit := do
  if !e.hasExprMVar then return
  if (← get).2.contains e then return
  modify fun (a, s) => (a, s.insert e)
  match e with
  | .mvar m => modify fun (a, s) => (a.push m, s)
  | .app f a => collect skipPf f; collect skipPf a
  | .lam _ t b _ | .forallE _ t b _ => collect skipPf t; collect skipPf b
  | .letE _ t v b _ => collect skipPf t; collect skipPf v; collect skipPf b
  | .mdata d x => unless skipPf && d.getBool `pf do collect skipPf x
  | .proj _ _ x => collect skipPf x
  | _ => pure ()

def reach (n : Nat) (es : Array (Nat × Nat × Name)) (src : Array Nat) : Array Bool := Id.run do
  let mut adj : Array (Array Nat) := Array.replicate n #[]
  for (x, y, _) in es do adj := adj.modify x (·.push y)
  let mut seen := Array.replicate n false
  let mut st := src
  for x in src do seen := seen.set! x true
  while !st.isEmpty do
    let x := st.back!; st := st.pop
    for y in adj[x]! do
      if !seen[y]! then seen := seen.set! y true; st := st.push y
  return seen

/-- Pass 1 only: puts a draft into the scratch environment, unchecked. -/
def addDraft (d : Declaration) : MetaM Unit := do
  setEnv (← ofExceptKernelException ((← getEnv).addDeclCore 0 0 d none (doCheck := false)))

/-- The draft of a theorem has a type and nothing to unfold. -/
def addDraftClaim (name : Name) (levelParams : List Name) (type : Expr) : MetaM Unit :=
  addDraft (.opaqueDecl { name, levelParams, type, value := mkConst ``True.intro, isUnsafe := false })

def closeModes (k : Nat) (lam : Bool) (e : Expr) : Expr := Id.run do
  let fv (i : Nat) := mkFVar ⟨Name.mkNum `_mode i⟩
  let e := e.replace fun x => match isMV x with
    | some i => some (if i < k then fv i else botE)
    | none => none
  let mut e := e.abstract ((List.range k).toArray.map fv)
  for _ in [0:k] do e := if lam then .lam `G gatesTy e .default else .forallE `G gatesTy e .default
  return e

/-- Number the variables, signature first, and compute the constraints between signature variables. -/
def finish (sigT : Array Expr) (sigV : Array Expr) (rest : Array Expr) : M (Nat × Nat × (Expr → MetaM Expr) × Array (Nat × Nat × Name) × Array (Nat × Nat)) := do
  let sigT ← sigT.mapM (instantiateMVars ·); let sigV ← sigV.mapM (instantiateMVars ·); let rest ← rest.mapM (instantiateMVars ·)
  let es ← (← get).edges.mapM fun (x, y, w) => return (← instantiateMVars x, ← instantiateMVars y, w)
  let (_, (a, _)) := (do
    for e in sigT do collect false e
    for e in sigV do collect true e : StateM _ Unit).run (#[], {})
  let k := a.size
  let seen0 : Std.HashSet Expr := a.foldl (fun s m => s.insert (mkMVar m)) {}
  let (_, (a, _)) := (do
    for e in sigV ++ rest do collect false e
    for (x, y, _) in es do collect false x; collect false y : StateM _ Unit).run (a, seen0)
  for i in [0:a.size] do a[i]!.assign (mv i)
  let node (x : Expr) : MetaM Nat := do
    match isMV (← instantiateMVars x) with | some i => return i + 1 | none => return 0
  let mut ed : Array (Nat × Nat × Name) := #[]
  let mut seen : Std.HashSet (Nat × Nat) := {}
  for (x, y, w) in es do
    let x ← node x; let y ← node y
    if x != y && x != 0 && !seen.contains (x, y) then seen := seen.insert (x, y); ed := ed.push (x, y, w)
  let mut sch := #[]
  for i in [1:k+1] do
    let r := reach (a.size + 1) ed #[i]
    if r[0]! then sch := sch.push (i, 0) else
      for j in [1:k+1] do if j != i && r[j]! then sch := sch.push (i, j)
  return (k, a.size, instantiateMVars, ed, sch)

def pass1 (c : Name) : M Unit := do
  modify fun s => { s with edges := #[], rel := {}, cache := {}, relF := {}, letF := {}, anch := #[], seenU := {}, cur := c }
  modifyThe Meta.State fun s => { s with mctx := {}, cache := {} }
  let c' := `P ++ c
  let reg (o p : Name) (k : Nat) : M Unit := modify fun s =>
    { s with prim := s.prim.insert o p, unprim := s.unprim.insert p o, nModes := s.nModes.insert p k }
  match ← getConstInfo c with
  | .thmInfo i =>
    let (t, _) ← visit i.type
    let (v, tv) ← visit i.value
    let v ← fit v tv t
    let (k, n, ins, ed, sch) ← finish #[t] #[] #[v]
    let t ← ins t; let v ← ins v
    addDraftClaim c' i.levelParams (closeModes k false t)
    reg c c' k
    modify fun s => { s with ann := s.ann.insert c { orig := c, nSig := k, nAll := n, type := t, value := v, edges := ed, scheme := sch } }
  | .defnInfo i =>
    let (t, _) ← visit i.type
    let (v, tv) ← visit i.value
    let v ← if ← isProp t then fit v tv t else do unify' tv t; pure v
    let (k, n, ins, ed, sch) ← finish #[t] #[v] #[]
    let t ← ins t; let v ← ins v
    addDraft (.defnDecl { i with name := c', type := closeModes k false t, value := closeModes k true v, all := [c'] })
    reg c c' k
    modify fun s => { s with ann := s.ann.insert c { orig := c, nSig := k, nAll := n, type := t, value := v, edges := ed, scheme := sch } }
  | .inductInfo i =>
    if i.all.length != 1 || i.numNested != 0 then throwError "mutual or nested {c}"
    let (t, _) ← visit i.type
    let lv := i.levelParams.map mkLevelParam
    withLocalDeclD `I t fun I => do
      modify fun s => { s with relF := s.relF.insert I.fvarId! }
      let mut cts := #[]
      for ct in i.ctors do
        let ty := (← getConstInfo ct).type.replace fun x => if x.isConstOf c then some I else none
        let (ty, _) ← visit ty
        -- the parameters are those of the type
        forallBoundedTelescope t i.numParams fun xs _ => do
          let mut b := ty
          for x in xs do
            let .forallE _ d bd _ := b | throwError "params"
            unify' (← inferType x) d
            b := bd.instantiate1 x
        cts := cts.push (ct, ty)
      let (k, n, ins, ed, sch) ← finish (#[t] ++ cts.map (·.2)) #[] #[]
      let t ← ins t
      let self := mkAppN (mkConst c' lv) ((List.range k).toArray.map mv)
      cts ← cts.mapM fun (n, ty) => return (n, (← ins ty).replaceFVar I self)
      addDraft (.inductDecl i.levelParams (k + i.numParams) [{ name := c', type := closeModes k false t, ctors := cts.toList.map fun (n, ty) => { name := `P ++ n, type := closeModes k false ty } }] false)
      reg c c' k; reg (c ++ `rec) (c' ++ `rec) k
      for (n, _) in cts do reg n (`P ++ n) k
      modify fun s => { s with ann := s.ann.insert c { orig := c, nSig := k, nAll := n, type := t, ctors := cts, edges := ed, scheme := sch } }
  | .ctorInfo _ | .recInfo _ => pure ()
  | _ => throwError "unsupported kind {c}"

/-! Pass 2 -/
def vname (pre o : Name) (v : Array Bool) : Name := Name.mkStr pre ("m" ++ String.ofList (v.toList.map fun b => if b then '1' else '0')) ++ o
def gF : Expr := mkFVar ⟨`_G⟩

def baseOf (env : Environment) (c : Name) : Name := match env.find? c with
  | some (.ctorInfo i) => i.induct
  | some (.recInfo i) => i.getMajorInduct
  | _ => c

/-- Substitute the modes; returns the instances that are needed. -/
partial def spec (env : Environment) (s : St) (val : Array Bool) (e : Expr) : StateM (Std.HashMap Expr Expr × Array (Name × Array Bool)) Expr := do
  match e with
  | .bvar _ | .sort _ | .lit _ | .fvar _ | .mvar _ => return e
  | _ =>
  if let some r := (← get).1[e]? then return r
  let isG (x : Expr) : Bool := match isMV x with | some i => val[i+1]! | none => false
  let r ← match e with
    | .mdata _ x => spec env s val x
    | .lam n t b bi => return .lam n (← spec env s val t) (← spec env s val b) bi
    | .forallE n t b bi => return .forallE n (← spec env s val t) (← spec env s val b) bi
    | .letE n t v b nd => return .letE n (← spec env s val t) (← spec env s val v) (← spec env s val b) nd
    | .proj n i x => return .proj n i (← spec env s val x)
    | _ =>
      let f := e.getAppFn; let as := e.getAppArgs
      match f with
      | .const c us =>
        if (isMV f).isSome then pure (if isG f then gF else botE)
        else if c == `WithGates.anyCoe then
          let S ← spec env s val as[0]!; let T ← spec env s val as[1]!; let h ← spec env s val as[2]!
          let rest ← (as.extract 3).mapM (spec env s val)
          pure (mkAppN (if S == T then h else mkApp3 f S T h) rest)
        else if c == `WithGates.projMark then
          let T ← spec env s val as[1]!
          let .proj _ i x := as[2]! | pure e
          pure (mkAppN (.proj T.getAppFn.constName! i (← spec env s val x)) (← (as.extract 3).mapM (spec env s val)))
        else if let some o := s.unprim.find? c then
          let k := s.nModes.find? c |>.getD 0
          let v := (as.extract 0 k).map isG
          modify fun (m, d) => (m, d.push (baseOf env o, v))
          pure (mkAppN (mkApp (mkConst (vname s.pre o v) us) gF) (← (as.extract k).mapM (spec env s val)))
        else pure (mkAppN f (← as.mapM (spec env s val)))
      | _ => pure (mkAppN (← spec env s val f) (← as.mapM (spec env s val)))
  modify fun (m, d) => (m.insert e r, d)
  return r

partial def erase (s : St) (e : Expr) : Expr := e.replace fun x =>
  match x.getAppFn with
  | .const c us =>
    if let some (o, _) := s.inst.find? c then some (mkAppN (mkConst o us) ((x.getAppArgs.extract 1).map (erase s)))
    else if let some k := s.nModes.find? c then some (mkAppN (mkConst c us) ((x.getAppArgs.extract k).map (erase s)))
    else none
  | _ => none

def modeFree (s : St) (e : Expr) : Bool :=
  (e.find? fun x => match x with | .const c _ => s.inst.contains c || s.nModes.contains c | _ => false).isNone

/-- A proof of T from h : S. -/
partial def coe (S T h : Expr) (fuel : Nat := 400) : M Expr := do
  let S := S.consumeMData.headBeta; let T := T.consumeMData.headBeta
  if S == T || fuel == 0 then return h
  let s ← get
  if modeFree s S && modeFree s T && !S.hasFVar then return h
  let imp (A B : Expr) : M Expr := withLocalDeclD `h A fun x => do mkLambdaFVars #[x] (← coe A B x (fuel - 1))
  let pred (d p q : Expr) : M Expr := withLocalDeclD `x d fun x => do mkLambdaFVars #[x] (← imp (mkApp p x).headBeta (mkApp q x).headBeta)
  let go : M Expr := do
    match ← step S T with
    | some (S', T') => coe S' T' h (fuel - 1)
    | none => return h
  match S, T with
  | .forallE _ d b _, .forallE n d' b' bi =>
    withLocalDecl n bi d' fun x => do
      let y ← if d != d' && (← isProp d') then coe d' d x (fuel - 1) else pure x
      mkLambdaFVars #[x] (← coe (b.instantiate1 y) (b'.instantiate1 x) (mkApp h y) (fuel - 1))
  | _, _ =>
    match S.getAppFn, T.getAppFn with
    | .const c us, .const c' _ =>
      let as := S.getAppArgs; let bs := T.getAppArgs
      if as.size != bs.size then go else
      if c == c' then
        if c == ``And && as.size == 2 then
          return mkAppN (mkConst ``And.imp) #[as[0]!, bs[0]!, as[1]!, bs[1]!, ← imp as[0]! bs[0]!, ← imp as[1]! bs[1]!, h]
        if c == ``Or && as.size == 2 then
          return mkAppN (mkConst ``Or.imp) #[as[0]!, bs[0]!, as[1]!, bs[1]!, ← imp as[0]! bs[0]!, ← imp as[1]! bs[1]!, h]
        if c == ``Not && as.size == 1 then return mkAppN (mkConst ``mt) #[bs[0]!, as[0]!, ← imp bs[0]! as[0]!, h]
        if c == ``Exists && as.size == 2 then
          return mkAppN (mkConst ``Exists.imp us) #[as[0]!, as[1]!, bs[1]!, ← pred as[0]! as[1]! bs[1]!, h]
        if c == `Filter.Eventually && as.size == 3 then
          return mkAppN (mkConst `WithGates.ev_mono us) #[as[0]!, as[1]!, bs[1]!, as[2]!, ← pred as[0]! as[1]! bs[1]!, h]
        if c == `Filter.Frequently && as.size == 3 then
          return mkAppN (mkConst `WithGates.fr_mono us) #[as[0]!, as[1]!, bs[1]!, as[2]!, ← pred as[0]! as[1]! bs[1]!, h]
        if primitive c then
          if as[0]! == bs[0]! then return h
          return mkApp (mkAppN (mkConst (`WithGates.mono ++ c)) bs) h
      let oS := (s.inst.find? c).map (·.1) |>.getD c
      let oT := (s.inst.find? c').map (·.1) |>.getD c'
      if oS == oT then
        if let some (_, cS) ← propStruct c then
          if c == c' && !s.nModes.contains c then return h
          if c == c' && as[0]! == bs[0]! then return h
          let some (_, cT) ← propStruct c' | return h
          let tS ← instantiateForall (cS.type.instantiateLevelParams cS.levelParams us) as
          let minor ← forallTelescope tS fun fs _ => do
            let mut tT ← instantiateForall (cT.type.instantiateLevelParams cT.levelParams us) bs
            let mut out := #[]
            for f in fs do
              let .forallE _ d bd _ := tT | throwError "fields"
              let dS ← inferType f
              let y ← if dS != d && (← isProp d) then coe dS d f (fuel - 1) else pure f
              out := out.push y; tT := bd.instantiate1 y
            mkLambdaFVars fs (mkAppN (mkAppN (mkConst cT.name us) bs) out)
          let r ← getConstInfo (c ++ `rec)
          let rus := if r.levelParams.length > us.length then Level.zero :: us else us
          return mkAppN (mkAppN (mkConst r.name rus) as) #[.lam `_ S T .default, minor, h]
      if (← height c) == 0 && (← height c') == 0 && c == c' then return h
      go
    | _, _ => go

partial def fill (e : Expr) : M Expr := do
  let memo ← IO.mkRef ({} : Std.HashMap Expr Bool)
  let rec has (e : Expr) : IO Bool := do
    match e with
    | .const c _ => return c == `WithGates.anyCoe
    | .app .. | .lam .. | .forallE .. | .letE .. | .proj .. | .mdata .. =>
      if let some b := (← memo.get)[e]? then return b
      let b ← match e with
        | .app f a => has f <||> has a
        | .lam _ t b _ | .forallE _ t b _ => has t <||> has b
        | .letE _ t v b _ => has t <||> has v <||> has b
        | .proj n _ x => if n.getRoot == `P then pure true else has x
        | .mdata _ x => has x
        | _ => pure false
      memo.modify (·.insert e b); return b
    | _ => return false
  Meta.transform e (usedLetOnly := false)
    (pre := fun x => do if ← has x then return .continue else return .done x)
    (post := fun x => do
      if x.isAppOf `WithGates.anyCoe && x.getAppNumArgs ≥ 3 then
        let as := x.getAppArgs
        return .done (mkAppN (← coe as[0]! as[1]! as[2]!) (as.extract 3))
      else if let .proj n i y := x then
        if n.getRoot == `P then return .done (.proj (← whnf (← inferType y)).getAppFn.constName! i y) else return .done x
      else return .done x)

partial def inst (env0 : Environment) (o : Name) (v : Array Bool) : M Unit := do
  let pre := (← get).pre
  let n := vname pre o v
  if (← get).done.contains n then return
  modify fun s => { s with done := s.done.insert n }
  let s ← get
  let a := (s.ann.find? o).get!
  let src := (List.range a.nSig).toArray.filterMap fun i => if v[i]! then some (i + 1) else none
  let val := reach (a.nAll + 1) a.edges src
  let ((t, vl, cts), (_, need)) := (do
    let t ← spec env0 s val a.type
    let vl ← if a.ctors.isEmpty && !(env0.find? o).get!.isInductive then spec env0 s val a.value else pure default
    let cts ← a.ctors.mapM fun (c, ty) => return (c, ← spec env0 s val ty)
    return (t, vl, cts) : StateM _ _).run ({}, #[])
  for (o', v') in need do inst env0 o' v'
  modifyThe Meta.State fun s => { s with mctx := {}, cache := {} }
  let lctx := (← getLCtx).mkLocalDecl gF.fvarId! `G gatesTy
  withLCtx lctx {} do
    let cl (lam : Bool) (e : Expr) : M Expr := do
      let e := (← fill e).abstract #[gF]
      return if lam then .lam `G gatesTy e .default else .forallE `G gatesTy e .default
    let reg (x y : Name) : M Unit := modify fun s => { s with inst := s.inst.insert y (x, v) }
    let t ← cl false t
    match (env0.find? o).get! with
    | .thmInfo i => addDecl (.thmDecl { name := n, levelParams := i.levelParams, type := t, value := ← cl true vl })
    | .defnInfo i => addDecl (.defnDecl { i with name := n, type := t, value := ← cl true vl, all := [n] })
    | .inductInfo i =>
      let cs ← cts.toList.mapM fun (c, ty) => do
        reg c (vname pre c v)
        return ({ name := vname pre c v, type := ← cl false ty } : Constructor)
      reg (o ++ `rec) (n ++ `rec)
      addDecl (.inductDecl i.levelParams (i.numParams + 1) [{ name := n, type := t, ctors := cs }] false)
    | _ => throwError "unsupported kind {o}"
    reg o n

/-- Dependent constants in dependency order. -/
partial def scan (env : Environment) (manual : NameMap Name) (c : Name) : StateM (NameSet × NameSet × Array Name) Unit := do
  if (← get).1.contains c then return
  modify fun (a, b, o) => (a.insert c, b, o)
  if manual.contains c then modify fun (a, b, o) => (a, b.insert c, o); return
  let some ci := env.find? c | return
  let mark : StateM (NameSet × NameSet × Array Name) Unit := modify fun (a, b, o) => (a, b.insert c, o.push c)
  let uses (e : Expr) : StateM (NameSet × NameSet × Array Name) Bool := do
    let mut r := false
    for d in e.getUsedConstants do
      scan env manual d
      if (← get).2.1.contains d then r := true
    return r
  match ci with
  | .thmInfo i => if ← uses i.type then discard (uses i.value); mark
  | .defnInfo i => let a ← uses i.type; let b ← uses i.value; if a || b then mark
  | .opaqueInfo i => let a ← uses i.type; let b ← uses i.value; if a || b then mark
  | .inductInfo i =>
    let mut r ← uses i.type
    for ct in i.ctors do r := (← uses (env.find? ct).get!.type) || r
    if r then mark
  | .ctorInfo i => scan env manual i.induct; if (← get).2.1.contains i.induct then modify fun (a, b, o) => (a, b.insert c, o)
  | .recInfo i => scan env manual i.getMajorInduct; if (← get).2.1.contains i.getMajorInduct then modify fun (a, b, o) => (a, b.insert c, o)
  | _ => pure ()

def countModes : Expr → Nat
  | .forallE _ d b _ => if d == gatesTy then countModes b + 1 else 0
  | _ => 0

/-- The constants that have a version written by hand. -/
def handWritten (env : Environment) : NameMap Name := Id.run do
  let mut manual : NameMap Name := {}
  for (c, _) in env.constants.map₁ do
    let u := `WithGates ++ (privateToUserName c)
    if c.getRoot != `WithGates && env.contains u && !u.isInternalDetail then manual := manual.insert c u
  for c in [`Notions.HasCircuit, `ThreeXors.HasCircuit] do manual := manual.insert c `ExtraGates.HasCircuit
  for c in [`Notions.HasOracleCircuit, `ThreeXors.HasOracleCircuit] do manual := manual.insert c `ExtraGates.HasOracleCircuit
  return manual.insert `ThreeXors.Scheme.CCA `ExtraGates.CCA

/-- Two markers for pass 1: `anyCoe S T h` stands where a proof of `T` from `h : S` is still to be found, and
`projMark` remembers the type of a structure that is projected. Pass 2 removes both. -/
def addMarkers : MetaM Unit := do
  let p : Level := .param `u; let q : Level := .param `v
  addDraftClaim `WithGates.anyCoe [] (.forallE `S (.sort 0) (.forallE `T (.sort 0) (.forallE `h (.bvar 1) (.bvar 1) .default) .default) .default)
  addDraft (.defnDecl {
    name := `WithGates.projMark, levelParams := [`u, `v], hints := .abbrev, safety := .safe
    type := .forallE `A (.sort p) (.forallE `T (.sort q) (.forallE `a (.bvar 1) (.bvar 2) .default) .default) .default
    value := .lam `A (.sort p) (.lam `T (.sort q) (.lam `a (.bvar 1) (.bvar 0) .default) .default) .default })

def lift (pre : Name) (roots : List Name) : MetaM Unit := do
  let env0 ← getEnv
  let manual := handWritten env0
  let mut nModes : NameMap Nat := {}
  for (_, u) in manual do nModes := nModes.insert u (countModes (env0.find? u).get!.type)
  let (_, (_, dep, order)) := (roots.forM (scan env0 manual)).run ({}, {}, #[])
  let act : M Unit := withTransparency .all do
    withoutModifyingEnv do
      addMarkers
      for c in order do pass1 c
    for r in roots do
      let some a := (← get).ann.find? r | throwError "{r} does not speak of circuits"
      inst env0 r ((List.range a.nSig).toArray.map fun i => !a.scheme.contains (i + 1, 0))
  act.run' { manual, nModes, dep, pre }

/-- `lift_to_extra_gates P : X Y` copies `X`, `Y` and what they rest on, under the prefix `P`. A circuit in `X` gets the
gates unless the proof needs it to be plain. -/
elab "lift_to_extra_gates " pre:ident " : " roots:(colGt ident)+ : command => Elab.Command.liftTermElabM do
  let roots ← roots.toList.mapM fun (r : Ident) => Elab.realizeGlobalConstNoOverloadWithInfo r
  withOptions (fun o => Elab.async.set (maxRecDepth.set (maxHeartbeats.set (smartUnfolding.set o false) 0) 100000) false) do
    withTheReader Core.Context ({ · with maxHeartbeats := 0 }) (lift pre.getId roots)

end GateLifting
