/- Replays theorems in Lean's kernel on top of Mathlib, together with every declaration of ours that they depend on.
Lean's own library, Mathlib and the packages beneath it are taken as given.
A theorem passes only if its type is a proposition defined in or under one of STATEMENTMODULES, which are compiled alone,
and it uses no axioms other than propext, Classical.choice and Quot.sound.
usage: replay ENDMODULES STATEMENTMODULES THEOREMS [proof-only=THEOREM] [CONTROL]   (comma-separated lists)
THEOREMS can be *, for all theorems of ENDMODULES, each as proof-only.
proof-only exempts one theorem from the condition on its type; it is then reported as PROOF-ONLY, never as PASS.
CONTROL plants a fault: tamper (a wrong proof), restate (the theorem states True), or corrupt (an ill-typed
definition under the statement).
OUTS names the folders with the compiled proofs (colon-separated), STOUT the folder with the statements, and GIVEN
those with Mathlib. also=MODULES replays the other theorems of these modules, as far as they are loaded.
alias=MODULE:NAME asks whether a name that MODULE exports is also a given one.
Besides the verdicts it prints what check.py judges over all groups: OPEN and COVERED for each proposition of
STATEMENTMODULES, and INSTANCE and SHADOW for definitions that can change how a statement reads. -/
import Lean
open Lean

def names (s : String) : Array Name := ((s.splitOn ",").filter (· != "")).toArray.map String.toName

def isGiven (m : Name) : Bool :=
  [`Init, `Std, `Lean, `Mathlib, `Batteries, `Aesop, `Qq, `ProofWidgets, `Plausible, `ImportGraph, `LeanSearchClient,
    `Cli].contains m.getRoot

def isStandard (n : Name) : Bool := [`propext, `Classical.choice, `Quot.sound].contains n

/-! A compiled file holds objects as they lay in memory, with cached hashes and flags that the kernel believes.
So every name, level, term and literal of ours is built again from its parts. -/

structure Rebuilt where
  names : Std.HashMap USize Name := {}
  levels : Std.HashMap USize Level := {}
  terms : Std.HashMap USize Expr := {}

abbrev Rebuild := StateRefT Rebuilt IO

@[noinline] def keep (n : Nat) : Nat := n

unsafe def number (n : Nat) : IO Nat := do
  unless isScalarObj n || (unsafeCast n : Int) > 0x7fffffffffffffff && n == n &&& keep n do throw (IO.userError "malformed number")
  return n

def text (s : String) : IO String := (String.fromUTF8? s.toUTF8).getDM (throw (IO.userError "malformed string"))

unsafe def name (n : Name) : Rebuild Name := do
  if let some r := (← get).names[ptrAddrUnsafe n]? then return r
  let r ← match n with
    | .anonymous => pure .anonymous
    | .str p s => pure (.str (← name p) (← text s))
    | .num p i => pure (.num (← name p) (← number i))
  modifyGet fun s => (r, { s with names := s.names.insert (ptrAddrUnsafe n) r })

unsafe def level (l : Level) : Rebuild Level := do
  if let some r := (← get).levels[ptrAddrUnsafe l]? then return r
  let r ← match l with
    | .zero => pure .zero
    | .succ a => pure (.succ (← level a))
    | .max a b => pure (.max (← level a) (← level b))
    | .imax a b => pure (.imax (← level a) (← level b))
    | .param n => pure (.param (← name n))
    | .mvar _ => throw (IO.userError "unknown universe")
  modifyGet fun s => (r, { s with levels := s.levels.insert (ptrAddrUnsafe l) r })

unsafe def term (e : Expr) : Rebuild Expr := do
  if let some r := (← get).terms[ptrAddrUnsafe e]? then return r
  let r ← match e with
    | .bvar i => pure (.bvar (← number i))
    | .sort l => pure (.sort (← level l))
    | .const n ls => pure (.const (← name n) (← ls.mapM level))
    | .app f a => pure (.app (← term f) (← term a))
    | .lam n t b i => pure (.lam (← name n) (← term t) (← term b) i)
    | .forallE n t b i => pure (.forallE (← name n) (← term t) (← term b) i)
    | .letE n t v b d => pure (.letE (← name n) (← term t) (← term v) (← term b) d)
    | .lit (.natVal n) => pure (.lit (.natVal (← number n)))
    | .lit (.strVal s) => pure (.lit (.strVal (← text s)))
    | .mdata _ b => term b
    | .proj n i b => pure (.proj (← name n) (← number i) (← term b))
    | .fvar _ | .mvar _ => throw (IO.userError "free variable")
  modifyGet fun s => (r, { s with terms := s.terms.insert (ptrAddrUnsafe e) r })

unsafe def constant (c : ConstantInfo) : Rebuild ConstantInfo := do
  let toConstantVal := { name := ← name c.name, levelParams := ← c.levelParams.mapM name, type := ← term c.type }
  match c with
  | .axiomInfo v => return .axiomInfo { v with toConstantVal }
  | .quotInfo v => return .quotInfo { v with toConstantVal }
  | .defnInfo v => return .defnInfo { v with toConstantVal, value := ← term v.value, all := ← v.all.mapM name }
  | .thmInfo v => return .thmInfo { toConstantVal, value := ← term v.value, all := ← v.all.mapM name }
  | .opaqueInfo v => return .opaqueInfo { v with toConstantVal, value := ← term v.value, all := ← v.all.mapM name }
  | .inductInfo v =>
    return .inductInfo { v with toConstantVal, numParams := ← number v.numParams, all := ← v.all.mapM name, ctors := ← v.ctors.mapM name }
  | .ctorInfo v => return .ctorInfo { v with toConstantVal, induct := ← name v.induct }
  | .recInfo v =>
    let rules ← v.rules.mapM fun r => return { r with ctor := ← name r.ctor, rhs := ← term r.rhs }
    return .recInfo { v with toConstantVal, rules, all := ← v.all.mapM name }

structure Loaded where
  modules : NameSet := {}
  given : Array Import := #[{ module := `Init }]
  constants : Std.HashMap Name ConstantInfo := {}
  home : Std.HashMap Name Name := {}
  clashes : NameSet := {}
  reducible : NameSet := {}

def same (a b : ConstantInfo) : Bool :=
  a.type == b.type && a.levelParams == b.levelParams &&
    (a.isTheorem && b.isTheorem || a.value? (allowOpaque := true) == b.value? (allowOpaque := true))

/-- Reads a module of ours and its imports. Of two declarations with the same name, the first that is read stays,
and the name is recorded if they differ. -/
unsafe def load (path : SearchPath) (s : Loaded) (m : Name) : IO Loaded := do
  unless m.components.all fun c => c.isStr && c.getString!.all fun a => a.isAlphanum || a == '_' do
    throw (IO.userError s!"the module name {m} is not plain")
  if s.modules.contains m then return s
  let s := { s with modules := s.modules.insert m }
  if isGiven m then return { s with given := s.given.push { module := m } }
  let some file ← path.findModuleWithExt "olean" m | throw (IO.userError s!"missing module {m}")
  let parts ← #[file, file.addExtension "server", file.addExtension "private"].filterM (·.pathExists)
  let some (data, _) := (← readModuleDataParts parts).back? | throw (IO.userError s!"missing module {m}")
  let s ← data.imports.foldlM (fun s i => do load path s (← (name i.module).run' {})) s
  let marks := data.entries.flatMap fun (ext, entries) => if ext == `reducibilityCore then entries else #[]
  let marks : Array (Name × ReducibilityStatus) := unsafeCast marks
  let opened ← (marks.filter fun (_, r) => !(r matches .semireducible | .irreducible)).mapM (name ·.1) |>.run' {}
  let s := { s with reducible := opened.foldl (·.insert ·) s.reducible }
  return (← (data.constants.mapM constant).run' {}).foldl (init := s) fun s c => match s.constants[c.name]? with
    | some d => if same c d then s else { s with clashes := s.clashes.insert c.name }
    | none => { s with constants := s.constants.insert c.name c, home := s.home.insert c.name m }

/-- The declarations beneath `roots` that the kernel does not have yet, and the faults among those that they mention. -/
def gather (env : Kernel.Environment) (ours : Std.HashMap Name ConstantInfo) (roots : Array Name) :
    Std.HashMap Name ConstantInfo × Array String := Id.run do
  let mut found := {}
  let mut faults := #[]
  let mut seen : Std.HashSet Name := {}
  let mut todo := roots.map fun n => (n, n)
  while !todo.isEmpty do
    let (n, user) := todo.back!; todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.find? n <|> ours[n]? | do faults := faults.push s!"missing {n}"; continue
    if c.isAxiom && !isStandard n then faults := faults.push s!"{user} uses the axiom {n}"
    if c.isUnsafe || c.isPartial then faults := faults.push s!"{user} uses the unsafe {n}"
    if (env.find? n).isSome then
      if ours[n]?.any fun d => !(c.isTheorem && d.isTheorem && c.type == d.type) then faults := faults.push s!"{n} is declared twice"
      continue
    found := found.insert n c
    let mut next := c.getUsedConstantsAsSet.toArray
    match c with
    | .inductInfo i => next := next ++ i.all ++ i.ctors
    | .ctorInfo c => next := next.push c.induct
    | .recInfo r => next := next ++ r.all
    | _ => pure ()
    if let .inductInfo _ := c then next := next.push (mkRecName n)
    todo := todo ++ next.map (·, n)
  return (found, faults)

structure Replayed where
  env : Kernel.Environment
  visited : NameSet := {}
  proofs : Array (Name × Task (Except Kernel.Exception Unit)) := #[]

def refuse (n : Name) (e : Kernel.Exception) : IO α := do
  throw (IO.userError s!"while replaying {n}: {← e.toMessageData {} |>.toString}")

/-- Sends `n` to the kernel after all that it mentions, which is the method of Lean's `Environment.replay`. A theorem
is checked on another thread, in the environment before it, while the replay goes on. Axioms are refused. -/
partial def send (found : Std.HashMap Name ConstantInfo) (n : Name) : StateRefT Replayed IO Unit := do
  let some c := found[n]? | return
  if (← get).visited.contains n then return
  modify fun s => { s with visited := s.visited.insert n }
  let add (d : Declaration) : StateRefT Replayed IO Unit := do
    match (← get).env.addDeclCore 0 0 d none with
    | .ok env => modify ({ · with env })
    | .error e => refuse n e
  for m in c.getUsedConstantsAsSet do send found m
  match c with
  | .defnInfo v => add (.defnDecl v)
  | .opaqueInfo v => add (.opaqueDecl v)
  | .thmInfo v =>
    let before := (← get).env
    let proof := Task.spawn fun _ => (before.addDeclCore 0 0 (.thmDecl v) none).map fun _ => ()
    match before.addDeclWithoutChecking (.thmDecl v) with
    | .ok env => modify fun s => { s with env, proofs := s.proofs.push (n, proof) }
    | .error e => refuse n e
  | .ctorInfo v => send found v.induct
  | .recInfo v => v.all.forM (send found)
  | .inductInfo v =>
    if ((← get).env.find? n).isSome then return  -- it came with another type of its mutual block
    let get (m : Name) : IO ConstantInfo := found[m]?.getDM (throw (IO.userError s!"missing {m}"))
    let types ← v.all.mapM fun t => do
      let .inductInfo i ← get t | throw (IO.userError s!"{t} is not an inductive type")
      let ctors ← i.ctors.mapM fun k => return ({ name := k, type := (← get k).type } : Constructor)
      return ({ name := t, type := i.type, ctors } : InductiveType)
    modify fun s => { s with visited := v.all.foldl (·.insert ·) s.visited }
    for t in types do
      for e in t.type :: t.ctors.map (·.type) do e.getUsedConstants.forM (send found)
    add (.inductDecl v.levelParams v.numParams types false)
  | _ => throw (IO.userError s!"{n} is an axiom or a quotient")

/-- Replays the declarations, waits for all proofs, and compares constructors and recursors with those that the kernel made. -/
def replay (env : Kernel.Environment) (found : Std.HashMap Name ConstantInfo) : IO Kernel.Environment := do
  let (_, s) ← (found.keys.forM (send found)).run { env }
  for (n, proof) in s.proofs do
    if let .error e ← IO.wait proof then refuse n e
  for (n, c) in found do
    let agrees := match c, s.env.find? n with
      | .ctorInfo a, some (.ctorInfo b) => a == b
      | .recInfo a, some (.recInfo b) => a == b
      | .inductInfo _, some (.inductInfo _) => true
      | .inductInfo _, _ | .ctorInfo _, _ | .recInfo _, _ | _, none => false
      | _, _ => true
    unless agrees do throw (IO.userError s!"the kernel makes another {n}")
  return s.env

/-- Every axiom beneath the given theorems, in Mathlib too. -/
def axiomsOf (env : Kernel.Environment) (roots : Array Name) : Array Name := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut axioms := #[]
  let mut todo := roots
  while !todo.isEmpty do
    let n := todo.back!; todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.find? n | continue
    if c.isAxiom then axioms := axioms.push n
    if let .inductInfo i := c then todo := todo ++ i.ctors
    todo := todo ++ c.type.getUsedConstants ++ ((c.value? (allowOpaque := true)).map Expr.getUsedConstants).getD #[]
  return axioms.qsort Name.lt

/-- The declarations of ours that give the type of `root` its meaning. Proofs are not followed. -/
def meaning (ours : Std.HashMap Name ConstantInfo) (root : ConstantInfo) : Array ConstantInfo := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut found := #[]
  let mut todo := root.type.getUsedConstants
  while !todo.isEmpty do
    let n := todo.back!; todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some c := ours[n]? | continue
    if c.isTheorem then continue
    found := found.push c
    if let .inductInfo i := c then todo := todo ++ i.ctors
    todo := todo ++ c.getUsedConstantsAsSet.toArray
  return found

/-- An opaque constant says nothing of its value, except the one behind an `irreducible_def`. -/
def isHidden : ConstantInfo → Bool
  | .opaqueInfo v => !(v.type.isAppOfArity ``Subtype 2 && v.type.appArg!.isAppOfArity ``Eq 2)
  | _ => false

/-- The expression names a definition or type of ours, once abbreviations are opened. -/
partial def mentionsOurs (ours : Loaded) (e : Expr) : Bool :=
  e.getUsedConstants.any fun n => match ours.constants[n]? with
    | some (.defnInfo d) => if d.hints matches .abbrev || ours.reducible.contains n then mentionsOurs ours d.value else true
    | some c => !c.isTheorem
    | none => false

/-- The result of a type, with abbreviations at its head opened. -/
partial def result (ours : Loaded) (type : Expr) : Expr :=
  let body := type.getForallBody
  match body.getAppFn.constName?.bind (ours.constants[·]?) with
  | some (.defnInfo d) =>
    if d.hints matches .abbrev || ours.reducible.contains d.name then result ours (d.value.beta body.getAppArgs) else body
  | _ => body

def isAuxRecursorName (n : Name) : Bool := [`below, `noConfusionType].contains n.components.getLast!

unsafe def givenClasses (env : Environment) : NameSet :=
  env.header.moduleData.foldl (init := {}) fun s data => data.entries.foldl (init := s) fun s (ext, entries) =>
    if ext == `Lean.classExtension then entries.foldl (fun s e => s.insert (unsafeCast e : ClassEntry).name) s else s

/-- A given name that the last parts of `n` spell. -/
def shadowed (env : Environment) (n : Name) : Option Name :=
  let parts := (privateToUserName n).eraseMacroScopes.components
  (List.range parts.length).tail.findSome? fun i =>
    let tail := (parts.drop i).foldl Name.appendCore .anonymous
    if (env.find? tail).any (!·.isTheorem) then some tail else none

unsafe def main (args : List String) : IO UInt32 := do
  let folders (v : String) : IO SearchPath := return (((← IO.getEnv v).getD "").splitOn ":").map System.FilePath.mk
  let statements ← (names args[1]!).foldlM (load (← folders "STOUT")) {}
  let all ← (names args[0]!).foldlM (load (← folders "OUTS")) statements
  initSearchPath (← findSysroot) (← folders "GIVEN")
  let given ← importModules all.given {}
  let classes := givenClasses given
  let stated (n : Name) := statements.home[n]?.any fun m => (names args[1]!).any (·.isPrefixOf m)
  let every := args[2]! == "*"
  let theorems := if !every then names args[2]! else all.constants.toArray.filterMap fun (n, c) =>
    if c.isTheorem && (names args[0]!).contains all.home[n]! && !given.contains n then some n else none
  let mut env := given.toKernelEnv
  let mut ours := all.constants
  let mut bad := 0
  let mut covered : NameSet := {}
  let mut noted : NameSet := {}
  let mut mentioned : NameSet := {}
  for t in theorems do
    if let some (.thmInfo v) := ours[t]? then
      if args.contains "tamper" then ours := ours.insert t (.thmInfo { v with value := mkConst `True.intro })
      if args.contains "restate" then
        ours := ours.insert t (.thmInfo { v with type := mkConst `True, value := mkConst `True.intro })
    let under := if every then #[] else all.constants[t]?.elim #[] (meaning all.constants)
    if args.contains "corrupt" then
      let some (.defnInfo d) := under.findRev? (·.isDefinition) | IO.println "nothing to corrupt"; return 0
      let (found, _) := gather env (ours.insert d.name (.defnInfo { d with value := mkConst `True.intro })) #[d.name]
      discard (replay env found)
      return 0
    let (found, faults) := gather env ours #[t]
    let mut faults := faults ++ (found.keysArray.filter all.clashes.contains).map (s!"{·} is declared twice")
    let proofOnly := every || args.contains s!"proof-only={t}"
    let mut statement := ""
    if faults.isEmpty then
      env ← replay env found
      ours := found.fold (fun s n _ => [mkRecName n, n].foldl (·.erase ·) s) ours
      for (n, c) in found do
        if let .inductInfo i := c then ours := (List.range i.numNested).foldl (fun s k => s.erase (mkRecName n |>.appendIndexAfter (k + 1))) ours
      match env.find? t with
      | some (.thmInfo v) =>
        if proofOnly then
          let outside := under.filter fun c => !statements.constants.contains c.name && !c.name.isInternalDetail
          unless outside.isEmpty do statement := s!" [{outside.size} declarations outside the trusted modules]"
        else if let .const s levels := v.type then
          if !(stated s && all.constants[s]?.any fun c => c.isDefinition || c.isInductive) then faults := faults.push "inline"
          else if levels != levels.eraseDups || !levels.all (·.isParam) then faults := faults.push "fixes a universe"
          statement := s!" : {s}"
        else faults := faults.push "inline"
      | _ => faults := faults.push "is not a theorem"
      faults := faults ++ (under.filter isHidden).map (s!"is stated with the opaque {·.name}")
    if faults.isEmpty then IO.println s!"{if proofOnly then "PROOF-ONLY" else "PASS"} {t}{statement} ({found.size} declarations replayed)"
    else bad := bad + 1; IO.println s!"FAIL {t} {"; ".intercalate (faults.toList.take 5)}"
    for c in under do mentioned := mentioned.insert c.name
    if proofOnly then continue
    for c in under do
      covered := covered.insert c.name
      if noted.contains c.name then continue
      noted := noted.insert c.name
      let r := result all c.type
      if c.isDefinition && r.getAppFn.constName?.any classes.contains && !mentionsOurs all r then
        IO.println s!"INSTANCE {c.name} {all.home[c.name]!}"
      unless c matches .ctorInfo _ | .recInfo _ || all.constants.contains c.name.getPrefix &&
          ((shadowed given c.name.getPrefix).isSome || c.name.components.getLast! == `decEq) do
        if let some n := shadowed given c.name then IO.println s!"SHADOW {c.name} {all.home[c.name]!} {n}"
    (← IO.getStdout).flush
  for a in args do
    if let ["alias", a] := a.splitOn "=" then
      if given.contains (a.splitOn ":")[1]!.toName then IO.println s!"SHADOW {a} {(a.splitOn ":")[0]!}"
  for (n, c) in statements.constants do
    if stated n && (c.isDefinition || c.isInductive) && c.type.getForallBody.isProp && !isAuxRecursorName n then
      IO.println s!"{if (if c.type.isProp then covered else mentioned).contains n then "COVERED" else "OPEN"} {n}"
  let also := args.foldl (fun s a => if let ["also", m] := a.splitOn "=" then s.insertMany (names m) else s) ({} : NameSet)
  let (found, faults) := gather env ours <| ours.toArray.filterMap fun (n, c) =>
    if c.isTheorem && also.contains all.home[n]! && !given.contains n then some n else none
  let faults := faults ++ (found.keysArray.filter all.clashes.contains).map (s!"{·} is declared twice")
  if faults.isEmpty then env ← replay env found
  else bad := bad + 1; IO.println s!"FAIL {"; ".intercalate (faults.toList.take 5)}"
  let axioms := axiomsOf env (theorems ++ found.keysArray)
  IO.println s!"AXIOMS {" ".intercalate (axioms.toList.map toString)}"
  unless axioms.all isStandard do bad := bad + 1
  IO.println s!"DONE bad={bad}"
  return if bad == 0 then 0 else 1
