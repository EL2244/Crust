import Lean
open Lean Meta Elab

/-! # Members of the types and instances of the premises under the listed theorems

Usage: `lean --run check/Inhab.lean JOB`, where JOB has lines `root LIBRARY`, `load MODULE`, `top THEOREM` and `listed THEOREM`.
A run names each task in a line `START key`, and ends if a task takes more than 150 s or, on Linux, 5 GB. The next run gets lines `done key` and `skip key`,
and a task that is skipped has the status `unknown`. The line `no branches` leaves the branches out.

A theorem on all members of an empty type, or under premises that never hold, says nothing. The program walks the statement of each
top, and unfolds the definitions of the roots in it. It collects the types of the roots that the statement quantifies over, the named
premises that it assumes, and each branch: the variables and premises above one conclusion. Then it searches for closed terms, which
the kernel checks. It prints tab-separated lines:

* `TYPE name kind role status sources tops` and `PREMISE name kind role status sources tops`, for the name at some arguments.
  The status is `shown` (a listed theorem, or a declaration outside Proof/, gives the term), `proof` (one under Proof/ does),
  `built` (the search unfolds or uses a constructor), `empty` (it, or the type of an argument, has no constructor or is known to be empty) or `none`.
* `BRANCH top status sources missing`. The status is `plain`, `shown` or `built` (values for all variables, with all premises, where
  `plain` has no named premise or extends to a longer branch), `named` (the same without the premises that have no name), `apart` (each named premise and type alone, at the arguments of the theorem) or `none`.

A term that is found may be a trivial one, and `none` says only that the search found no term. -/

def libraries : List String := ["Init", "Std", "Lean", "Lake", "Mathlib", "Batteries", "Aesop", "Qq", "ProofWidgets",
  "ImportGraph", "LeanSearchClient", "Plausible", "Cli", "Aeneas", "AeneasMeta"]

/-- A term under `n` binders, from the declaration `src`. Tiers: 0 listed, 1 Witness, 2 other files outside Proof/, 3 Proof/. -/
structure Fact where
  (src : Name) (tier : Nat) (levels : List Name) (n : Nat) (type term : Expr) (rank : Nat)
  deriving Inhabited
structure Need where
  (kind : String) (roles : List String) (tops : Array Name)
structure Branch where
  (top : Name) (levels : List Name) (n : Nat) (type : Expr)
structure Goal where
  (id : MVarId) (depth : Nat) (late inner : Bool := false)
  deriving Inhabited
structure Store where
  facts : Std.HashMap Name (Array Fact) := {}
  sides : Std.HashMap (Name × Name) (Array Fact) := {}
  waiting : Std.HashMap Name (Array Name) := {}
  walked : NameSet := {}
  steps : Nat := 0
  made : Nat := 0
  types : Std.HashMap Name Need := {}
  premises : Std.HashMap Name Need := {}
  branches : Array Branch := #[]
  seen : Std.HashSet (Name × Expr) := {}
  settled : Std.HashMap Expr (Option Expr) := {}
  values : Std.HashMap Expr Expr := {}
  searched : Std.HashMap (Expr × Bool × Nat) (Option (Array Name)) := {}
  carriers : Array Name := #[]
  used : Array Name := #[]
  nodes : Nat := 0
  start : Nat := 0
  share : Option (Nat × Nat) := none
structure Setup where
  roots : List Name
  listed : NameSet
  tier : Nat := 2
  build : Bool := false
  again : Bool := false
  trace : Bool := false
  since : IO.Ref (Option Nat)
  (done skip : Std.HashSet String)
abbrev M := ReaderT Setup (StateRefT Store MetaM)

def moduleOf (env : Environment) (c : Name) : Name :=
  match env.getModuleIdxFor? c with
  | some i => env.header.modules[i.toNat]!.module
  | none => .anonymous
def ours (c : Name) : M Bool := return (← read).roots.contains (moduleOf (← getEnv) c).getRoot
def library (c : Name) : M Bool := return libraries.contains (moduleOf (← getEnv) c).getRoot.toString
def mentionsOurs (e : Expr) : M Bool := e.getUsedConstants.anyM fun c => return c.getRoot == `_inhab || (← ours c)
def tierOf (c : Name) : M Nat := do
  if (← read).listed.contains c then return 0
  let parts := (moduleOf (← getEnv) c).components.map toString
  return if parts.any (·.startsWith "Witness") then 1 else if parts.contains "Proof" then 3 else 2

/-- A task that is named ahead of its work, so that the next run can skip it if this run ends in it. -/
def task (key : String) (x : M Unit) : M Unit := do
  if (← read).skip.contains key then return
  IO.println s!"START\t{key}"; (← IO.getStdout).flush; (← read).since.set (some (← IO.monoMsNow)); resetCache; x
/-- One step with a bound on its work. -/
def bounded {α} (x : MetaM (Option α)) (work := 1500) : MetaM (Option α) :=
  tryCatchRuntimeEx (withCurrHeartbeats <| withTheReader Core.Context ({ · with maxHeartbeats := work * 1000 }) x) fun _ => pure none
def holds (x : MetaM Bool) (work := 1500) : MetaM Bool := return (← bounded (some <$> x) work).getD false

/-- Head reduction that keeps definitions, and reads a field of a known structure. -/
partial def norm (e : Expr) : M Expr := do
  let e ← instantiateMVars e
  let e := (← bounded (some <$> whnfCore e.cleanupAnnotations)).getD e |>.cleanupAnnotations
  let some c := e.getAppFn.constName? | return e
  let some p ← getProjectionFnInfo? c | return e
  if p.fromClass && (← library c) then return e
  let some r ← bounded do (← unfoldDefinition? e).mapM fun (x : Expr) => whnfCore x | return e
  if r.getAppFn.isProj || r.getAppFn.isConstOf c then return e else norm r
def unfold (e : Expr) : M (Option Expr) := do
  let some c := e.getAppFn.constName? | return none
  if ← isProjectionFn c then return none
  bounded (unfoldDefinition? e (ignoreTransparency := c.getRoot != `_inhab))

def declare (d : Declaration) : M Bool := do
  match (← getEnv).addDeclCore 400000000 100000 d none with
  | .ok env => setEnv env; return true
  | .error e =>
    if (← read).trace then IO.println s!"  kernel: {← (e.toMessageData (← getOptions)).toString}"
    return false
/-- A name for a term under binders, so that later terms stay short. The kernel checks it. -/
def named (levels : List Name) (xs : Array Expr) (type value : Expr) : M (Option Expr) := do
  let name := Name.num `_inhab (← modifyGet fun s => (s.made, { s with made := s.made + 1 }))
  let proof ← isProp type
  let type ← instantiateMVars (← mkForallFVars xs type); let value ← instantiateMVars (← mkLambdaFVars xs value)
  unless ← declare (if proof then .thmDecl { name, levelParams := levels, type, value }
    else .defnDecl { name, levelParams := levels, type, value, hints := .abbrev, safety := .safe }) do return none
  unless proof do setIrreducibleAttribute name
  return mkAppN (mkConst name (levels.map .param)) xs

def maps : List Name := [`Function.Embedding.refl, `Equiv.refl, `PMF.pure, `LinearMap.id, `RingHom.id, `AddMonoidHom.id, `MonoidHom.id,
  `LinearEquiv.refl, `RingEquiv.refl, `AddEquiv.refl, `MulEquiv.refl, `AlgHom.id, `LinearIsometryEquiv.refl, `OrderIso.refl]
def mapTypes : List Name := [`Function.Embedding, `Equiv, `PMF, `LinearMap, `RingHom, `AddMonoidHom, `MonoidHom, `LinearEquiv, `RingEquiv,
  `AddEquiv, `MulEquiv, `AlgHom, `LinearIsometryEquiv, `OrderIso]

/-- A bound such as `chance ≤ 1`. -/
def range (t : Expr) : Bool := t.isAppOfArity ``LE.le 4 && (t.appArg!.nat? == some 1 || t.appFn!.appArg!.nat? == some 0)
/-- A proposition of the libraries is found by its head and the first name outside the libraries in one of its last two arguments. -/
def keys (t : Expr) : M (List (Name × Name)) := do
  let env ← getEnv; let args := t.getAppArgs
  let first (e : Expr) := e.find? fun x => x.isConst && !libraries.contains (moduleOf env x.constName!).getRoot.toString
  return ((args.extract (args.size - 2)).toList.filterMap first).eraseDups.map fun x => (t.getAppFn.constName!, x.constName!)
def record (src : Name) (tier : Nat) (levels : List Name) (xs : Array Expr) (term atom : Expr) : M Unit := do
  let some c := atom.getAppFn.constName? | return
  let lib ← library c; let proof ← isProp atom
  if lib && !mapTypes.contains c && !(proof && (tier < 2 && (← mentionsOurs atom) || range atom)) then return
  let again ← xs.anyM fun x => return (← inferType x).getForallBody.getAppFn.isConstOf c
  let xs' ← xs.filterM fun x => return !(← x.fvarId!.getBinderInfo).isInstImplicit
  let f : Fact := { src, tier, levels, n := xs.size, type := ← mkForallFVars xs atom, term := ← mkLambdaFVars xs term,
                    rank := xs'.size + 5 * (← xs'.filterM (isProof ·)).size + (if again then 40 else 0) + (if !proof && term.getUsedConstants.any (fun c => c.getRoot == `_inhab || c == ``Classical.choose) then 20 else 0) }
  if lib && proof then
    for k in ← keys atom do modify fun s => { s with sides := s.sides.alter k fun a => some ((a.getD #[]).push f) }
  else modify fun s => { s with facts := s.facts.alter c fun a => some ((a.getD #[]).push f) }

def note (top c : Name) (kind role : String) (premise : Bool) : M Unit :=
  let add (m : Std.HashMap Name Need) := m.alter c fun
    | none => some ⟨kind, [role], #[top]⟩
    | some n => some { n with roles := n.roles.insert role, tops := if n.tops.contains top then n.tops else n.tops.push top }
  modify fun s => if premise then { s with premises := add s.premises } else { s with types := add s.types }
def kindOf (c : Name) : M String := do
  let env ← getEnv
  return if env.isProjectionFn c then "field" else if isClass env c then "class" else if isStructure env c then "structure"
    else if env.find? c matches some (.inductInfo _) then "inductive" else "def"

/-- A type with no constructor. -/
def bare (t : Expr) : MetaM Bool := do
  let some t ← bounded (some <$> whnfD t) | return false
  let some (.inductInfo v) := t.getAppFn.constName?.bind (← getEnv).find? | return false
  return v.ctors.isEmpty
/-- The types and named premises that a binder of type `t` asks for. -/
partial def asks (top : Name) (t : Expr) (role : String) (d := 0) : M Unit := do
  if d > 30 then return
  let t ← norm t; let go (t : Expr) (role := role) := asks top t role (d + 1)
  let under (f : Expr) (role := role) := do forallBoundedTelescope (← whnf (← inferType f)) (some 1) fun xs _ => go (f.beta xs) role
  if let .forallE n a b i := t then return ← unless ← bare a do withLocalDecl n i a fun x => go (b.instantiate1 x)
  let some c := t.getAppFn.constName? | return
  let args := t.getAppArgs
  if [``Exists, ``Subtype, ``Sigma, ``PSigma].contains c && args.size == 2 then go args[0]!; under args[1]!
  else if [``And, ``Prod, ``PProd, ``Nonempty, ``Inhabited, `Fact].contains c then args.forM (go ·)
  else if c == ``Or then args.forM (go · (if role == "assumed" then "either" else role))
  else if ← isProp t then
    if ← ours c then
      if ← forallTelescopeReducing (← getConstInfo c).type fun _ s => pure s.isSort then note top c (← kindOf c) role true
    else if let some (_, l, r) := t.eq? then
      if let some f := l.getAppFn.constName? then if r.isConstOf ``true && (← ours f) then note top f "test" role true
  else
    if (← ours c) && !(← isProjectionFn c) && !isMatcherCore (← getEnv) c && (← forallTelescopeReducing (← getConstInfo c).type fun _ s => pure s.isSort) then note top c (← kindOf c) role false
    if !(← library c) || c == `Set.Elem then if let some u ← unfold t then return ← go u
    for a in args do
      forallTelescope (← inferType a) fun xs s => do
        if s.isSort && !s.isProp then go (a.beta xs) (if role == "assumed" then "inside" else role)

/-- The walk over a statement: `term` proves or has the type `t` under the binders `xs`. -/
partial def walk (src : Name) (tier : Nat) (levels : List Name) (top : Bool) (xs : Array Expr) (term : Option Expr) (t : Expr) (d := 0) : M Unit := do
  let branch (xs : Array Expr) : M Unit := do
    unless top && (← xs.anyM fun x => do mentionsOurs (← inferType x)) do return
    let type ← mkForallFVars xs (mkConst ``True)
    modify fun s => if s.seen.contains (src, type) then s else
      { s with seen := s.seen.insert (src, type), branches := s.branches.push ⟨src, levels, xs.size, type⟩ }
  if d > 120 || (← modifyGet fun s => (s.steps, { s with steps := s.steps + 1 })) > 20000 then
    if top then IO.println s!"CUT\t{src}"
    return
  if xs.isEmpty && !top && tier < 2 && (← isProp t) then
    if (← get).seen.contains (.anonymous, t) then return
  if xs.isEmpty && term.isSome then modify fun s => { s with seen := s.seen.insert (.anonymous, t) }
  let t ← norm t; let go := fun xs term t => tryCatchRuntimeEx (walk src tier levels top xs term t (d + 1)) fun e => do
    if top then IO.println s!"CUT\t{src}\t{((← e.toMessageData.toString).take 200).replace "\n" " "}"
  let both (f g : Name) (a b : Expr) := do
    go xs (← term.mapM fun h => mkAppOptM f #[t.appFn!.appArg!, t.appArg!, h]) a
    go xs (← term.mapM fun h => mkAppOptM g #[t.appFn!.appArg!, t.appArg!, h]) b
  if let .forallE n a b i := t then
    if top then asks src a (if b.isConstOf ``False then "denied" else "assumed")
    return ← withLocalDecl n i a fun x => go (xs.push x) (term.map (mkApp · x)) (b.instantiate1 x)
  let some c := t.getAppFn.constName? | branch xs
  let args := t.getAppArgs
  if c == ``And then both ``And.left ``And.right args[0]! args[1]!
  else if c == ``Iff then
    if top then branch xs; args.forM (asks src · "side")
    let some h := term | return
    walk src tier levels false xs (← mkAppOptM ``Iff.mp #[args[0]!, args[1]!, h]) (← mkArrow args[0]! args[1]!) (d + 1)
    walk src tier levels false xs (← mkAppOptM ``Iff.mpr #[args[0]!, args[1]!, h]) (← mkArrow args[1]! args[0]!) (d + 1)
  else if c == ``Prod then both ``Prod.fst ``Prod.snd args[0]! args[1]!
  else if c == ``Not then
    if let some h := term then record src tier levels xs h t
    go xs term (← mkArrow args[0]! (mkConst ``False))
  else if c == ``False then branch xs.pop
  else if c == ``Or then
    if let some h := term then record src tier levels xs h t
    if top then go xs none args[0]!; go xs none args[1]!
  else if c == ``Exists || c == ``Subtype then
    let member ← term.bindM fun h => do
      if c == ``Subtype then return some (← mkAppOptM ``Subtype.val #[args[0]!, args[1]!, h], ← mkAppOptM ``Subtype.property #[args[0]!, args[1]!, h])
      let w ← mkAppOptM ``Classical.choose #[args[0]!, args[1]!, h]; let p ← mkAppOptM ``Classical.choose_spec #[args[0]!, args[1]!, h]
      if tier > 1 then return some (w, p)
      let some w ← named levels xs args[0]! w | return none
      return (← named levels xs (args[1]!.beta #[w]) p).map (w, ·)
    if let some (w, p) := member then
      walk src tier levels false xs w args[0]! (d + 1)
      go xs p (args[1]!.beta #[w])
    else withLocalDeclD `x args[0]! fun x => go (xs.push x) none (args[1]!.beta #[x])
  else if c == ``Nonempty || c == ``Inhabited then
    branch xs
    let some h := term | return
    let w ← mkAppOptM (if c == ``Nonempty then ``Classical.choice else ``Inhabited.default) #[args[0]!, h]
    let some w ← if tier > 1 then pure (some w) else named levels xs args[0]! w | return
    walk src tier levels false xs w args[0]! (d + 1)
  else
    if let some h := term then record src tier levels xs h t
    unless ← ours c do return ← branch xs
    if tier < 2 || !(← isProp t) then if let some u ← unfold t then return ← go xs term u
    if isStructure (← getEnv) c && (← isProp t) && tier < 2 then
      let fields := getStructureFields (← getEnv) c
      if let some h := term then
        let h ← mkExpectedTypeHint h t
        for f in fields do let p ← mkProjection h f; go xs p (← inferType p)
        unless fields.isEmpty do return
    branch xs

def skipped (c : Name) : MetaM Bool := do
  let env ← getEnv; let u := privateToUserName c
  return u.isInternalDetail || isAuxRecursor env c || isNoConfusion env c || isMatcherCore env c
    || u matches .str _ "inj" | .str _ "injEq" | .str _ "sizeOf_spec" | .str _ "ctorIdx" | .str _ "noConfusionType" | .str _ "eq_def" | .str _ "ctorElim"
def walkDecl (c : Name) (top := false) : M Unit := do
  if (← get).walked.contains c then return
  modify fun s => { s with walked := s.walked.insert c, steps := 0 }
  let v ← getConstInfo c
  tryCatchRuntimeEx (withLCtx {} {} <| withNewMCtxDepth <| walk c (← tierOf c) v.levelParams top #[] (some (mkConst c (v.levelParams.map .param))) v.type)
    fun e => do if top then IO.println s!"CUT\t{c}\t{((← e.toMessageData.toString).take 200).replace "\n" " "}"
/-- The heads of the conclusions of a statement, with nothing unfolded. -/
partial def heads (t : Expr) : List Name :=
  let t := t.consumeMData.getForallBody.consumeMData; let args := t.getAppArgs
  match t.getAppFn.constName? with
  | some c =>
    if [``And, ``Iff, ``Prod, ``Nonempty, ``Inhabited].contains c then args.toList.flatMap heads
    else if [``Exists, ``Subtype].contains c && args.size == 2 then heads args[0]! ++ (if let .lam _ _ b _ := args[1]! then heads b else heads args[1]!)
    else [c]
  | none => []
/-- Closed uses of a constructor inside a statement or a definition. -/
def written (c : Name) (e : Expr) : M Unit := do
  let v ← getConstInfo c; let env ← getEnv
  e.forEach fun s => do
    if s.hasLooseBVars then return
    let some (.ctorInfo k) := s.getAppFn.constName?.bind env.find? | return
    if s.getAppNumArgs == k.numParams + k.numFields && (← ours k.name) then
      if let some t ← bounded (some <$> inferType s) then record c (← tierOf c) v.levelParams #[] s (← norm t)
/-- The steps `have` of a proof under Witness/, closed over the variables that they read. -/
def steps (c : Name) (proof : Expr) : M Unit := do
  let found ← IO.mkRef #[]
  let _ ← bounded (work := 20000) <| some <$> Meta.forEachExpr proof fun e => do
    let .letE _ t v _ _ := e | return
    if ← isProp t then found.modify (·.push (← Closure.mkValueTypeClosure t v true))
  for r in ← found.get do
    unless r.levelParams.isEmpty && (← mentionsOurs r.type) do continue
    let some h ← named [] #[] r.type r.value | continue
    modify ({ · with steps := 0 }); tryCatchRuntimeEx (walk c 1 [] false #[] h r.type) fun _ => pure ()
def factsFor (c : Name) : M (Array Fact) := do
  let setup ← read
  let all := (← get).waiting.getD c #[]; let now ← all.filterM fun w => return (← tierOf w) ≤ setup.tier
  let later ← all.filterM fun w => return (← tierOf w) > setup.tier
  unless now.isEmpty do modify fun s => { s with waiting := s.waiting.insert c later }; now.forM (walkDecl ·)
  let fs := ((← get).facts.getD c #[]).filter (·.tier ≤ setup.tier)
  return (fs.qsort fun a b => a.rank < b.rank || a.rank == b.rank && a.tier < b.tier).take 60

def groundLevels (e : Expr) : MetaM Expr := do
  for u in (collectLevelMVars {} (← instantiateMVars e)).result do assignLevelMVar u .zero
  instantiateMVars e
/-- Tactics for a proposition with no unknown. -/
def settle (g : MVarId) (t : Expr) : M Bool := do
  let t ← groundLevels t
  if let some known := (← get).settled[t]? then
    if let some p := known then g.assign p
    return known.isSome
  let env ← getEnv
  let defs ← t.getUsedConstants.filterM fun c => do
    return !(← library c) && !isPrivateName c && c.getRoot != `_inhab && env.find? c matches some (.defnInfo _) && !(← skipped c) && !(← isInstance c)
  let list := ", ".intercalate (defs.toList.take 12 |>.map fun c => s!"_root_.{c}")
  let decided ← bounded (work := 500) <| g.withContext do
    let r ← whnfD (← mkDecide t)
    if r.isConstOf ``true then return some (some (← mkDecideProof t))
    return if r.isConstOf ``false then some none else none
  let mut found := decided.join
  let order := [``LE.le, ``LT.lt, ``Ne].any t.isAppOf
  let scripts := if t.isAppOf `Function.Injective then ["exact Function.injective_of_subsingleton _", "exact fun _ _ h => h", "simp"]
    else if defs.isEmpty then ["norm_num", if order then "positivity" else "simp"] ++ if t.hasFVar || t.isForall then ["omega", "(intros; simp_all)"] else []
    else ["decide +kernel", s!"norm_num [{list}]", if order then "positivity" else s!"simp [{list}]"] ++ if t.hasFVar || t.isForall then [s!"(intros; simp_all [{list}])"] else []
  for s in if decided.isSome then [] else scripts do
    let .ok code := Parser.runParserCategory env `tactic s | continue
    let before ← getMCtx
    found ← bounded (work := 2500) <| g.withContext do
      let m ← mkFreshExprSyntheticOpaqueMVar t
      let (left, _) ← runTactic m.mvarId! code { errToSorry := false }
      let p ← instantiateMVars m
      return if left.isEmpty && !p.hasSorry && !p.hasExprMVar then some p else none
    Core.resetMessageLog
    if found.isSome then break
    setMCtx before
  unless t.hasFVar do modify fun s => { s with settled := s.settled.insert t found }
  if let some p := found then g.assign p
  return found.isSome

def numbers : List Name := [``Nat, ``Int, `Real, `Rat, `NNReal, `ENNReal, `ENat, `PNat, `Complex]
/-- The order of work: the goal with the least number comes first. -/
def priority (g : Goal) (t : Expr) : M Nat := g.id.withContext do
  let head := t.getAppFn; let open' := t.hasExprMVar
  if head.isMVar then return 10
  if t.getForallBody.isSort then return 5
  let some c := t.getForallBody.getAppFn.constName? | return if open' then 9 else 0
  let lib ← library c
  if open' && isMatcherCore (← getEnv) c then return 9
  if ← isProp t then
    if !open' || t.isAppOf ``And || t.isAppOf ``Exists then return 0
    if g.late then return 9
    if !lib then return if t.isForall then 2 else 1
    if t.isAppOf ``Eq && (t.appArg!.isMVar || t.appFn!.appArg!.isMVar) || t.isAppOf ``Membership.mem && (t.appArg!.isMVar || t.appFn!.appArg!.isMVar) then return 1
    return if t.isAppOf ``Nonempty || (← t.getUsedConstants.anyM fun c => return !(← library c)) then 2 else 9
  if lib && isClass (← getEnv) c then return if open' then 9 else 0
  if g.late then return 9
  if let some p ← getProjectionFnInfo? c then  -- a field waits for its structure
    if g.depth > 0 && (t.getForallBody.getAppArgs[p.numParams]?.any (·.isMVar)) then return 9
  if numbers.contains c then return if t.isConstOf ``Nat then 6 else 8
  return if !lib then 3 else if mapTypes.contains c then 4 else 7

partial def members (s : Expr) : List Expr :=
  if s.isAppOfArity ``List.cons 3 || s.isAppOfArity ``Insert.insert 5 then s.appFn!.appArg! :: members s.appArg!
  else if s.isAppOfArity ``Singleton.singleton 4 then [s.appArg!] else []
def unify (a b : Expr) : MetaM Bool := holds <| approxDefEq <| isDefEq a b
def spent : M Bool := do
  let s ← get; let work := (← IO.getNumHeartbeats) - s.start
  return s.nodes > 400 || work > 18000000 || s.share.any fun (n, w) => s.nodes > n || work > w
/-- One of the first choices may spend a part of the work alone. -/
def sharing (x : M Bool) : M Bool := do
  let s ← get
  if s.share.isSome then return ← x
  set { s with share := some (s.nodes + 100, (← IO.getNumHeartbeats) - s.start + 4500000) }
  try x finally modify ({ · with share := none })

mutual
/-- Finds values for all goals. Goals that share no unknown are solved apart. -/
partial def solve (gs : List Goal) : M Bool := do
  let gs ← gs.filterM fun g => return !(← g.id.isAssigned) && !(← g.id.isDelayedAssigned)
  if gs.isEmpty then return true
  modify fun s => { s with nodes := s.nodes + 1 }
  if ← spent then return false
  let rows ← gs.toArray.mapM fun g => g.id.withContext do
    let t ← norm (← g.id.getType)
    let mut unknowns := (← getMVars t).push g.id
    for x in ← getLCtx do unknowns := unknowns ++ (← getMVars x.type)
    return (g, t, ← priority g t, unknowns)
  let score := fun (g, _, p, _) => 10 * p + if p == 3 || p == 4 then  -- a value waits for the types that read it
    (if rows.any fun (h, _, q, u) => h.id != g.id && q ≤ 4 && u.contains g.id then 45 - 10 * p else 0) else (0 : Nat)
  let first := rows.foldl (fun a b => if score b < score a then b else a) rows[0]!
  let mut reached : Std.HashSet MVarId := .ofArray first.2.2.2
  let mut near := #[]; let mut far := rows.filter (·.1.id != first.1.id); let mut more := true
  while more do
    let (a, b) := far.partition (·.2.2.2.any reached.contains)
    more := !a.isEmpty; near := near ++ a; far := b; reached := a.foldl (·.insertMany ·.2.2.2) reached
  if (← read).trace then IO.println s!"  {first.1.depth} [{first.2.2.1}] {← first.1.id.withContext (ppExpr first.2.1)}"
  let (g, t, order, _) := first; let alone := near.isEmpty && g.depth > 0 && !t.hasMVar && !t.hasFVar
  if let some e := (← get).values[t]? then if alone then g.id.assign e; return ← solve (far.toList.map (·.1))
  unless ← g.id.withContext (step g t order (near.toList.map (·.1)) (near.map (·.2.1))) do return false
  if alone then
    let e ← instantiateMVars (.mvar g.id)
    unless e.hasMVar || e.hasFVar do modify fun s => { s with values := s.values.insert t e }
  solve (far.toList.map (·.1))

partial def step (g : Goal) (t : Expr) (order : Nat) (rest : List Goal) (around : Array Expr) : M Bool := do
  let setup ← read; let env ← getEnv; let proof ← isProp t; let open' := t.hasExprMVar
  let attempt (x : M Bool) : M Bool := do
    if ← spent then return false
    let before ← getMCtx; let used := (← get).used
    if ← tryCatchRuntimeEx x fun _ => pure false then return true
    setMCtx before; modify fun s => { s with used }; return false
  let give (e : Expr) (new : Array Expr := #[]) (cost := 1) : M Bool := attempt do
    unless ← unify (← inferType e) t do return false
    g.id.assign e; solve (new.toList.map ({ id := ·.mvarId!, depth := g.depth + cost }) ++ rest)
  let mark (c : Name) : M Unit := do if g.depth == 0 then modify fun s => { s with used := s.used.push c }
  let use (f : Fact) : M Bool := attempt do
    if g.depth == 0 && setup.build then  -- work is kept for a term that is built
      if setup.again && f.tier < 3 || (← get).nodes > 200 || (← IO.getNumHeartbeats) - (← get).start > 9000000 then return false
    let us ← f.levels.mapM fun _ => mkFreshLevelMVar
    let (ys, _, atom) ← forallMetaBoundedTelescope (f.type.instantiateLevelParams f.levels us) f.n
    let atom := atom.consumeMData.headBeta
    unless atom.getAppNumArgs == t.getAppNumArgs && (← unify atom.getAppFn t.getAppFn) do return false
    unless ← (atom.getAppArgs.zip t.getAppArgs).allM fun (a, b) => unify a b do return false
    g.id.assign ((f.term.instantiateLevelParams f.levels us).beta ys); mark f.src
    sharing (solve (ys.toList.map ({ id := ·.mvarId!, depth := g.depth + 3 }) ++ rest))
  let apply (c : Name) (cost := 1) : M Bool := attempt do
    let e ← mkConstWithFreshMVarLevels c
    let (ys, _, b) ← forallMetaTelescope (← inferType e)
    unless ← unify b t do return false
    g.id.assign (mkAppN e ys); solve (ys.toList.map ({ id := ·.mvarId!, depth := g.depth + cost, late := g.late && cost == 0, inner := g.inner && cost == 0 }) ++ rest)
  let constructors (c : Name) : M Bool := do
    let some (.inductInfo v) := env.find? c | return false
    let weight (k : Name) := (env.find? k).elim 0 fun k => k.type.getForallBinderNames.length + if v.isRec && (k.type.getForallBinderNames.length > v.numParams) &&
      (k.type.find? fun | .forallE _ a .. => a.getForallBody.isAppOf c | _ => false).isSome then 100 else 0
    (v.ctors.toArray.qsort (weight · < weight ·)).anyM (apply ·)
  let local' : M Bool := do
    (← getLCtx).anyM fun x => if x.isImplementationDetail then pure false else give x.toExpr
  let postpone : M Bool := if open' && !g.late && !g.inner then solve ({ g with late := true } :: rest) else pure false
  let changed (u : Expr) : M Bool := attempt do
    let m ← mkFreshExprMVar u; g.id.assign m; solve ({ g with id := m.mvarId!, depth := g.depth + 1 } :: rest)
  let instance' (cls : Expr) (f : Expr → MetaM Expr) : M Bool := do
    let before ← getMCtx
    let some i ← bounded (work := 3000) do synthInstance? (← if cls.hasExprMVar then pure cls else groundLevels cls) | setMCtx before; return false
    give (← f i)
  if g.depth > 14 then return false
  if order == 10 then return ← local'
  if t.getForallBody.isSort then
    let (xs, s) ← forallTelescope t fun xs s => return (xs.size, s)
    let over (e : Expr) : M Expr := forallBoundedTelescope t xs fun xs _ => mkLambdaFVars xs e
    let u ← instantiateLevelMVars s.sortLevel!
    let small := [mkConst ``Unit, mkConst ``Bool, mkApp (mkConst `ZMod) (mkNatLit 2), mkConst ``Nat, mkConst ``Int, mkConst `Real, mkConst `Complex,
      mkApp (mkConst `ZMod) (mkNatLit 3), mkApp (mkConst `ZMod) (mkNatLit 257), mkConst ``PUnit [u], mkConst ``Empty].filter (env.contains ·.getAppFn.constName!)
      ++ (← get).carriers.toList.map mkConst
    return ← (if u.isZero then [mkConst ``True, mkConst ``False] else small).anyM fun e => do give (← over e)
  if let .forallE n a b i := t then
    if (← isClass? t).isSome then if ← instance' t pure then return true
    let entered := attempt do
      let (_, m) ← (← g.id.change t false).intro1; solve ({ g with id := m, inner := proof && open' && !g.late } :: rest)
    if proof then
      if !open' && !(← mentionsOurs t) then return ← attempt (settle g.id t <&&> solve rest)
      return ← local' <||> (if open' then entered <||> postpone else attempt (settle g.id t <&&> solve rest) <||> entered)
    let same := forallTelescope t fun xs b => do
      let fits ← xs.filterM fun x => do withNewMCtxDepth <| holds (isDefEq (← inferType x) b)
      fits.mapM fun x => mkLambdaFVars xs x
    let constant := do
      if b.hasLooseBVars || (← isClass? a).isSome then return false
      let m ← mkFreshExprMVar b; give (.lam n a m i) #[m] 0
    return ← (do (← same).anyM (give ·)) <||> constant <||> (pure b.hasLooseBVars <&&> entered)
  let some c := t.getAppFn.constName? | local' <||> attempt (pure (proof && !open') <&&> settle g.id t <&&> solve rest)
  let lib ← library c; let free := setup.build || g.depth > 0 || !(← ours c)
  let factsIn (low high : Nat) : M Bool := do ((← factsFor c).filter fun f => low ≤ f.rank && f.rank < high && (g.depth ≤ 6 || f.rank == 0)).anyM use
  let facts := factsIn 0 1000
  if proof then
    if [``And, ``Exists, ``True].contains c then return ← apply (c ++ `intro) 0
    if c == ``Nonempty then return ← (pure !open' <&&> instance' t pure) <||> apply ``Nonempty.intro 0
    if ← local' then return true
    if !lib then
      if ← facts then return true
      if ← isProjectionFn c then return ← postpone <||> attempt (pure !open' <&&> settle g.id t <&&> solve rest)
      unless free || (← isReducible c) do return false
      let built (x : M Bool) := attempt do (do if ← isReducible c then pure () else mark `built); x
      if let some u ← unfold t then return ← built (changed u)
      return ← built (constructors c <||> postpone <||> (pure !open' <&&> settle g.id t <&&> solve rest))
    if c == ``Eq && open' then if ← apply ``Eq.refl then return true
    if c == ``Membership.mem && t.appFn!.appArg!.isMVar && !g.late then
      if ← ([``List.mem_singleton_self, `Finset.mem_singleton_self, `Set.mem_univ, ``Option.mem_some_self].filter env.contains).anyM (apply ·) then return true
    if c == `Set.Nonempty && env.contains `PMF.support_nonempty then if ← apply `PMF.support_nonempty then return true
    if c == ``Membership.mem && t.appArg!.isMVar then
      let s := t.appFn!.appArg!
      if s.isAppOf ``List.nil then return false
      if ← (members s ++ members ((← unfold s).getD s)).anyM fun e => attempt (unify t.appArg! e <&&> solve (g :: rest)) then return true
    if (!g.late || !open') && g.depth ≤ 4 && (← t.getUsedConstants.anyM fun c => return !(← library c)) then
      let sides := (← get).sides; let near := (← keys t).toArray.flatMap (sides.getD · #[])
      if ← ((near.qsort (·.rank < ·.rank)).take 40).anyM use then return true
    if c == ``Membership.mem && t.appArg!.isMVar && t.appFn!.appArg!.isAppOf `PMF.support then if ← apply `Set.Nonempty.some_mem then return true
    if c == ``Or then if ← apply ``Or.inl 0 <||> apply ``Or.inr 0 then return true
    if c == `Fact then if ← (pure !open' <&&> instance' t pure) <||> apply `Fact.mk 0 then return true
    if !open' then
      unless setup.build || g.depth > 0 || !t.isAppOf ``Eq || !t.appArg!.isConstOf ``true || !(← mentionsOurs t) do return false
      return ← attempt (((pure (isClass env c) <&&> attempt (do let some i ← bounded (synthInstance? t) | return false
                                                                g.id.assign i; return true)) <||> settle g.id t) <&&> solve rest)
    return ← postpone
  if lib && isClass env c then
    return ← instance' t pure <||> (pure (c == ``Decidable) <&&> apply ``Classical.propDecidable) <||> (pure (c == `Fintype && !open' && (← bounded (synthInstance? t)).isNone) <&&> apply `Fintype.ofFinite)
      <||> (pure (c == ``Inhabited) <&&> apply ``Inhabited.mk 0)
  if ← local' then return true
  let default' := do
    if open' then return false
    instance' (← mkAppM ``Nonempty #[t]) fun i => mkAppOptM ``Classical.choice #[t, i]
  if numbers.contains c || c == ``Fin || c == `ZMod then
    let mut values := #[]
    for k in if numbers.contains c then [1, 2, 0, 3] else [0, 1] do if let some e ← bounded (some <$> mkNumeral t k) then values := values.push e
    if c != ``Nat && numbers.contains c && values.size == 4 then
      if let some e ← bounded (some <$> mkAppM ``HDiv.hDiv #[values[0]!, values[1]!]) then values := values.insertIdx! 1 e
    for p in around do
      if (p.isAppOfArity ``LE.le 4 || p.isAppOfArity ``LT.lt 4 || p.isAppOfArity ``Dvd.dvd 4) && !values.isEmpty then
        let (l, r) := (p.appFn!.appArg!, p.appArg!)
        if r == .mvar g.id && !l.hasExprMVar && !l.hasFVar then 
          values := #[← if p.isAppOf ``LT.lt then do mkAdd l (← mkNumeral t 1) else pure l] ++ values
        if l == .mvar g.id && !r.hasExprMVar && !r.hasFVar && !p.isAppOf ``LT.lt then values := values.push r
    return ← values.toList.eraseDups.anyM (give ·) <||> (pure values.isEmpty <&&> (postpone <||> default' <||> constructors c))
  if rest.isEmpty && g.depth > 0 then if ← default' then return true
  let plain ← match env.find? c with
    | some (.inductInfo v) => v.ctors.allM fun k => do forallTelescope (← getConstInfo k).type fun xs _ => (xs.extract v.numParams).allM fun x => return !(← isProof x)
    | _ => pure !(← isProjectionFn c)
  if !lib && free && plain && !isClass env c then
    let built : M Bool := attempt do
      mark `built
      if let some u ← unfold t then changed u else constructors c
    return ← factsIn 0 1 <||> built <||> factsIn 1 1000 <||> postpone <||> default'
  if mapTypes.contains c && open' then if ← (maps.filter env.contains).anyM (apply ·) then return true
  if ← facts then return true
  if ← isProjectionFn c then return ← postpone <||> default'
  if !lib then
    if isClass env c then if ← instance' t pure then mark `instance; return true
    unless free || (← isReducible c) do return false
    let built (x : M Bool) := attempt do mark `built; x
    if let some u ← unfold t then return ← built (changed u)
    return ← built (constructors c <||> default')
  if mapTypes.contains c then if ← (pure !open' <&&> (maps.filter env.contains).anyM (apply ·)) <||> postpone then return true
  if c == `Set || c == `Finset then
    if open' && !g.late && !g.inner then return ← postpone
    return ← [c ++ `univ, ``EmptyCollection.emptyCollection, c ++ `singleton].filter env.contains |>.anyM (apply ·)
  let zero := do let some e ← bounded (some <$> mkNumeral t 0) | return false
                 give e
  if c == ``Unit || c == ``PUnit then return ← apply ``PUnit.unit
  let some' := do
    if open' then return false
    let cls ← mkAppM ``Inhabited #[t]
    if (← bounded (synthInstance? cls)).isSome then instance' cls fun i => mkAppOptM ``Inhabited.default #[t, i] else default'
  if let some u ← unfold t then return ← zero <||> changed u <||> some'
  if [``Prod, ``Sum, ``Option, ``List, ``Bool, ``Subtype, ``Sigma].contains c then constructors c else zero <||> some' <||> constructors c
end

/-- Searches for the arguments `wanted` of a term of type `∀ xs, True`, and for those that their types read. The kernel checks the result. -/
def search (levels : List Name) (n : Nat) (type : Expr) (wanted : Nat → Bool) (build : Bool) (target := false) : M (Option (Array Name)) := do
  let (n, type) ← forallBoundedTelescope type n fun xs b => do
    let mut keep := #[]; let mut read : CollectFVars.State := {}
    for i in (List.range n).reverse do
      if wanted i || read.fvarSet.contains xs[i]!.fvarId! then keep := keep.push xs[i]!; read := collectFVars read (← inferType xs[i]!)
    return (keep.size, ← mkForallFVars keep.reverse b)
  if let some known := (← get).searched[(type, build, target.toNat)]? then return known
  let result ← withReader ({ · with tier := if build then 3 else 2, build, again := build && target }) <| withNewMCtxDepth do
    let closed := type.instantiateLevelParams levels (← levels.mapM fun _ => mkFreshLevelMVar)
    let (xs, _, _) ← forallMetaBoundedTelescope closed n
    let start ← IO.getNumHeartbeats
    modify fun s => { s with used := #[], nodes := 0, start }
    let goals ← xs.toList.mapM fun x => do return { id := x.mvarId!, depth := if target && x == xs.back! || !target && (← isProof x) then 0 else 1 }
    unless ← solve goals do return none
    for _ in [0:3] do  -- unification can leave unknowns of its own
      let left ← (← getMVars (mkAppN (mkConst ``True) xs)).filterM fun m => return !(← m.isDelayedAssigned)
      unless ← solve (left.toList.map ({ id := ·, depth := 1 })) do return none
    let proof ← forallBoundedTelescope closed n fun ys _ => mkLambdaFVars ys (mkConst ``True.intro)
    let whole ← groundLevels (mkAppN proof xs)
    let sound := !whole.hasMVar && !whole.hasFVar && !whole.hasSorry && (← named [] #[] (mkConst ``True) whole).isSome
    if (← read).trace then IO.println s!"  values {← whole.getAppArgs.mapM fun x => toString <$> ppExpr x}"
    unless sound do IO.println s!"REFUSED\t{((toString (← ppExpr type)).take 200).replace "\n" " "}"
    let used := (← get).used
    return if sound then some used else none
  modify fun s => { s with searched := s.searched.insert (type, build, target.toNat) result }
  return result

def shown (xs : Array Name) : String := ",".intercalate (xs.toList.eraseDups.take 4 |>.map toString)
/-- A binder has a type that is empty in plain sight. -/
def empty (type : Expr) (n : Nat) : M Bool := forallBoundedTelescope type n fun xs _ => xs.anyM fun x => do
  let t ← inferType x
  return (← bare t) || (← getEnv).contains `IsEmpty && (← bounded do synthInstance? (← mkAppM `IsEmpty #[← whnfD t])).isSome
def reportNeed (what : String) (c : Name) (need : Need) : M Unit := do
  let v ← getConstInfo c
  let (n, type) ← forallTelescopeReducing v.type fun xs _ => do
    let e := mkAppN (mkConst c (v.levelParams.map .param)) xs
    let e ← if need.kind == "test" then mkEq e (mkConst ``true) else pure e
    return (xs.size + 1, ← mkForallFVars xs (← mkArrow e (mkConst ``True)))
  let last := fun i => i + 1 == n
  if (← read).done.contains s!"{what}:{c}" then return
  let found ← IO.mkRef ("unknown", #[])
  task s!"{what}:{c}" do found.set <| ← do
    if let some u ← search v.levelParams n type last false true then pure (if u.contains `built || u.isEmpty then "built" else "shown", u)
    else if let some u ← search v.levelParams n type last true true then pure (if u.contains `built || u.isEmpty then "built" else "proof", u)
    else if ← empty type n then pure ("empty", #[]) else pure ("none", #[])
  let (status, by') ← found.get
  let doc := (← findSimpleDocString? (← getEnv) c).getD ""
  let role := if ["Open:", "Premise:"].any fun w => (doc.splitOn w).length > 1 then "marked"
    else (["assumed", "either", "inside", "side", "denied"].find? need.roles.contains).getD ""
  IO.println s!"{what}\t{c}\t{need.kind}\t{role}\t{status}\t{shown by'}\t{",".intercalate (need.tops.toList.map toString)}"

def reportBranch (b : Branch) : M (String × Array Name × String) := do
  let rows ← forallBoundedTelescope b.type b.n fun xs _ => xs.mapM fun x => do
    let t ← inferType x; let before ← get
    set { before with types := {}, premises := {} }; asks b.top t "assumed"
    let after ← get; set { after with types := before.types, premises := before.premises }
    let names := (after.premises.toList ++ if ← isProp t then [] else after.types.toList).filterMap fun (c, n) => if n.roles == ["inside"] then none else some c
    let head := (← norm t).getForallBody; let chosen := fun (e : Expr) => e.getAppFn.constName?.any (·.getRoot == `_inhab)
    let field ← head.getAppFn.constName?.elim (pure false) (isProjectionFn ·)
    return (← isProp t, names, chosen head || field && head.getAppArgs.any chosen)
  let named' := fun i => !rows[i]!.2.1.isEmpty
  let all := fun i => rows[i]!.1 || !rows[i]!.2.2  -- a type that the theorem itself chooses is left out
  let premises := rows.any fun r => r.1 && !r.2.1.isEmpty
  if premises then if let some u ← search b.levels b.n b.type all false then return ("shown", u, "")
  if let some u ← search b.levels b.n b.type all true then return (if premises then "built" else "plain", u, "")
  if (List.range b.n).any (fun i => rows[i]!.1 && !named' i) then
    if premises then if let some u ← search b.levels b.n b.type named' false then return ("named", u, "")
    if let some u ← search b.levels b.n b.type named' true then return ("named", u, "")
  let missing ← (List.range b.n).filterM fun i => do
    return named' i && (← search b.levels b.n b.type (· == i) false).isNone && (← search b.levels b.n b.type (· == i) true).isNone
  let names := fun (is : List Nat) => shown (is.flatMap (rows[·]!.2.1)).toArray
  return if missing.isEmpty then ("apart", #[], names ((List.range b.n).filter named')) else ("none", #[], names missing)

def report (tops : Array Name) (only : List Name) (branches : Bool) : M Unit := do
  if (← getEnv).contains `ZMod then  -- a larger field for the search
    let fact := mkApp (mkConst `Fact) (mkApp (mkConst `Nat.Prime) (mkNatLit 257)); let m ← mkFreshExprMVar fact.appArg!
    if ← settle m.mvarId! fact.appArg! then
      if let some (.const c _) ← named [] #[] fact (← mkAppOptM `Fact.mk #[fact.appArg!, m]) then addInstance c .global 1000
  let env ← getEnv; let mut eager := #[]; let mut inside := #[]
  for m in env.header.moduleNames, data in env.header.moduleData do
    if libraries.contains m.getRoot.toString then continue
    for v in data.constants do
      unless (v matches .thmInfo _ | .defnInfo _) && !(← skipped v.name) do continue
      let tier ← tierOf v.name
      if tier == 1 && v.type == mkSort 1 && v.levelParams.isEmpty && (← ours v.name) then modify fun s => { s with carriers := (s.carriers.push v.name).take 8 }
      if tier < 2 && (← ours v.name) || range v.type.getForallBody && v.type.getNumHeadForalls < 9 then eager := eager.push v.name
      else for c in (heads v.type).eraseDups do
        if !(← library c) || mapTypes.contains c && tier < 3 && (← ours v.name) then
          modify fun s => { s with waiting := s.waiting.alter c fun a => some ((a.getD #[]).push v.name) }
      if tier < 3 && (← ours v.name) then inside := inside.push (v.name, if let .defnInfo d := v then d.value else v.type)
  for c in tops do if env.contains c then task s!"walk:{c}" (walkDecl c true) else IO.println s!"CUT\t{c}\tno such theorem"
  for c in (← eager.filterM fun c => return (← tierOf c) == 0) ++ eager do task s!"walk:{c}" (walkDecl c)
  for (c, e) in inside do written c e
  for c in eager do if let some (.thmInfo v) := env.find? c then
    if ((moduleOf env c).toString.splitOn ".Witness").length > 1 then task s!"steps:{c}" (steps c v.value)
  let s ← get; let traced {α : Type} (c : Name) (x : M α) : M α := withReader ({ · with trace := only.contains c }) x
  let sorted := fun (m : Std.HashMap Name Need) => (m.toArray.qsort (·.1.toString < ·.1.toString)).filter fun r => only.isEmpty || only.contains r.1
  for (c, need) in sorted s.types do traced c <| reportNeed "TYPE" c need
  for (c, need) in sorted s.premises do traced c <| reportNeed "PREMISE" c need
  let mut known : Std.HashMap Expr (String × Array Name × String) := {}; let mut count : NameMap Nat := {}
  for b in if branches then s.branches.qsort (·.n > ·.n) else #[] do
    unless only.isEmpty || only.contains b.top do continue
    let key := s!"BRANCH:{b.top}:{count.getD b.top 0}"; count := count.insert b.top (count.getD b.top 0 + 1)
    if (← read).done.contains key then continue
    unless known.contains b.type do
      let r ← IO.mkRef ("unknown", #[], ""); task key do r.set (← traced b.top <| reportBranch b)
      known := known.insert b.type (← r.get)
    let r := known[b.type]!
    if ["shown", "built", "plain"].contains r.1 then  -- the values serve each branch that this one extends
      for k in [1:b.n] do
        let shorter ← forallBoundedTelescope b.type k fun xs _ => mkForallFVars xs (mkConst ``True)
        known := known.insertIfNew shorter (if r.1 == "built" then ("plain", r.2) else r)
    IO.println s!"BRANCH\t{b.top}\t{r.1}\t{shown r.2.1}\t{r.2.2}\t{key}"
    if !only.isEmpty then IO.println s!"  {← ppExpr b.type}"

unsafe def main (args : List String) : IO UInt32 := do
  let job :: only := args | do IO.eprintln "usage: Inhab.lean JOB [NAME...]   (with names: those alone, with the steps of the search)"; return 2
  let rows := (← IO.FS.lines job).map (·.splitOn " ")
  let words (k : String) := rows.filterMap fun | [a, b] => if a == k then some b else none | _ => none
  let under (k : String) := (words k).map String.toName
  initSearchPath (← findSysroot); enableInitializersExecution
  let env ← importModules ((under "load").map fun module => { module }) {} (loadExts := true)
  let options := synthInstance.maxHeartbeats.set (maxHeartbeats.set (maxRecDepth.set (Elab.async.set {} false) 2000) 5000) 2000
  let cx : Core.Context := { fileName := "inhab", fileMap := default, maxRecDepth := 2000, maxHeartbeats := 0, options }
  let since ← IO.mkRef (some (← IO.monoMsNow))
  let watch ← IO.asTask (prio := .dedicated) do
    while true do
      let some t ← since.get | break
      let status ← try IO.FS.lines "/proc/self/status" catch _ => pure #[]
      let memory := (status.find? (·.startsWith "RssAnon:")).bind fun l => (String.ofList (l.toList.filter Char.isDigit)).toNat?
      if (← IO.monoMsNow) > t + 150000 || memory.any (· > 5000000) then IO.Process.forceExit 3
      IO.sleep 200
  let setup : Setup := { roots := (under "root").toList, listed := (under "top" ++ under "listed").foldl (·.insert ·) {}, since,
                         done := .ofArray (words "done"), skip := .ofArray (words "skip") }
  let _ ← try (((report (under "top") (only.map String.toName) (words "no").isEmpty).run setup).run' {}).run'.toIO cx { env } finally since.set none
  let _ ← IO.wait watch
  IO.println "END"
  return 0
