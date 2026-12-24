import Lean
open Lean
/-! For each group of theorems: the definitions of the listed sources that the STATEMENTS of the theorems mention, closed under unfolding. Proofs are not followed. Names given as stops are not unfolded (tests that are run, not read).
   A theorem under a choice is part of the definition: its statement is followed. Lines variable, notation (and include, omit for theorems) above a declaration are counted with it; lines open, namespace are printed and counted apart.
   Prints a count for each group, and writes the text of all groups to the output, used before user, each definition once; then the elaborated type of each theorem (not counted; the notation Reg for Nat is undone). -/
partial def owner (env : Environment) (n : Name) : Option (Name × DeclarationRanges) :=
  match env.find? n with
  | some (.ctorInfo c) => owner env c.induct
  | _ => match env.getProjectionFnInfo? n with
    | some p => owner env p.ctorName
    | none => match declRangeExt.find? (level := .exported) env n <|> declRangeExt.find? (level := .server) env n with
      | some r => some (n, r)
      | none => match n with | .str p _ | .num p _ => owner env p | _ => none
structure S where
  seen : NameSet := {}
  out : Array (Name × Nat × Nat) := #[]
  lib : NameSet := {}
  odd : Array Name := #[]
/-- the theorems under Exists.choose, Classical.choose -/
partial def chosen (env : Environment) (v : Expr) (l : Array Name := #[]) : Array Name :=
  let hd := fun (e : Expr) => match e.appArg!.getAppFn.constName? with
    | some n => if n.isInternalDetail then ((env.find? n).bind (·.value? true)).bind (·.getLambdaBody.getAppFn.constName?) else some n
    | none => none
  match v.find? fun e => (e.isAppOfArity ``Exists.choose 3 || e.isAppOfArity ``Classical.choose 3) && (hd e).any (!l.contains ·) with
  | some e => chosen env v (l.push (hd e).get!) | none => l
partial def go (env : Environment) (own : Name → Option Name) (stop : List Name) (root : Bool) (n : Name) : StateM S Unit := do
  if (← get).seen.contains n || stop.contains n then return
  modify fun s => { s with seen := s.seen.insert n }
  let some m := own n | modify fun s => { s with lib := s.lib.insert n }
  let some c := env.find? n | return
  let deps : Array Name := match c with
    | .thmInfo t => if root then t.type.getUsedConstants else #[]
    | .defnInfo d => d.type.getUsedConstants ++ d.value.getUsedConstants
    | .inductInfo i => i.type.getUsedConstants ++ i.ctors.toArray ++ i.all.toArray
    | .ctorInfo k => k.type.getUsedConstants.push k.induct
    | .recInfo r => r.all.toArray
    | c => c.type.getUsedConstants
  if c matches .thmInfo _ && !root then return
  if c matches .opaqueInfo _ || c matches .axiomInfo _ || c.isUnsafe || (Compiler.getImplementedBy? env n).isSome || isExtern env n then modify fun s => { s with odd := s.odd.push n }
  if let .defnInfo d := c then for t in chosen env d.value do go env own stop true t
  for d in deps do go env own stop false d
  if let some (o, r) := owner env n then
    if o ≠ n then go env own stop false o else modify fun s => { s with out := s.out.push (m, r.range.pos.line, if c matches .thmInfo _ then 0 else r.range.endPos.line) }
unsafe def main (a : List String) : IO Unit := do
  initSearchPath (← findSysroot); enableInitializersExecution
  let env ← importModules #[{ module := a[1]!.toName }] {} (loadExts := true)
  let file := fun (r : String) (m : Name) => s!"{r}/{m.toString.replace "." "/"}.lean"
  let mut src : Std.HashMap Name (Array String) := {}
  for m in env.header.moduleNames do for r in (a[0]!.splitOn ":").reverse do if ← System.FilePath.pathExists (file r m) then src := src.insert m (← IO.FS.lines (file r m))
  -- context lines: (line, for theorems only, ends in "in"); an indented line goes with the line that it continues
  let heads := src.map fun _ f => (f.zipIdx.foldl (fun (s : List (Nat × Bool × Bool) × String) (x, i) => let h := if x.startsWith " " then s.2 else x; let has := fun (k : List String) => k.any (h.startsWith ·)
    (if has ["variable", "local ", "scoped ", "infix", "prefix", "postfix", "notation", "open", "namespace", "include", "omit"] then (i + 1, has ["include", "omit"], x.endsWith " in") :: s.1 else s.1, h)) ([], "")).1.reverse
  let own := fun n => (env.getModuleIdxFor? n).bind fun i => let m := env.header.moduleNames[i.toNat]!; if src.contains m then some m else none
  let mut done : Std.HashSet (Name × Nat) := {}; let mut txt := ""; let mut lib : NameSet := {}; let mut opens := 0; let mut shown : NameSet := {}
  let o := ((({} : Options).setBool `pp.deepTerms true).set `pp.maxSteps (999999 : Nat)).set `maxRecDepth (99999 : Nat)
  let pp := fun (n : Name) => do let (x, _) ← (Meta.MetaM.run' (Meta.ppExpr (env.find? n).get!.type)).toIO { fileName := "", fileMap := default, options := o, maxRecDepth := 99999, maxHeartbeats := 0 } { env }; pure s!"-- type of {n}\n{(x.pretty 180).replace "Reg" "ℕ"}\n"
  for g in a.drop 3 do
    let [l, r] := g.splitOn "=" | throw (.userError g)
    let p := r.splitOn "-"; let nm := fun (s : String) => (s.splitOn ",").map (·.toName)
    for t in nm p[0]! do if !env.contains t then throw (.userError s!"no {t}")
    let (_, s) := ((nm p[0]!).forM (go env own (nm (p.getD 1 "")) true)).run {}
    let mut mine : Std.HashSet (Name × Nat) := {}; let mut bytes := 0; let mut fresh := 0; let mut no := 0; let mut body := ""; let mut last := Name.anonymous
    for (m, b, e) in s.out do
      let f := src[m]!; let th := e = 0; let mut e := e
      if e = 0 then      -- a theorem: its statement only
        e := b; while e < f.size ∧ (f[e - 1]!.splitOn "theorem ").length < 2 ∨ f[e - 1]!.startsWith "/--" ∧ !f[e]!.startsWith " " do e := e + 1
        while e < f.size ∧ !(f[e - 1]!.endsWith ":= by" || f[e - 1]!.endsWith "=> by" || f[e - 1]!.endsWith ":=" || (f[e]!.take 1).toString ≠ " " ∧ !f[e - 1]!.startsWith "/--") do e := e + 1
      let op := fun (x : String) => x.startsWith "open" || x.startsWith "namespace"
      let ctx := (heads[m]!.filter fun (i, k, one) => i < b && (th || !k) && (!one || i + 1 = b)).map (·.1)
      for i in ctx ++ List.range' b (e + 1 - b) do
        if !mine.contains (m, i) then
          mine := mine.insert (m, i); bytes := bytes + f[i - 1]!.utf8ByteSize + 1
          if op f[i - 1]! then no := no + 1
          if !l.startsWith "#" ∧ !done.contains (m, i) then
            done := done.insert (m, i); if op f[i - 1]! then opens := opens + 1 else fresh := fresh + 1
            if last ≠ m then body := body ++ s!"-- {m}\n"; last := m
            body := body ++ s!"{i}  {f[i - 1]!}\n"
    let h := s!"{l}: declarations {s.out.size}, lines {mine.size - no}, bytes {bytes}, new lines {fresh}, library names {s.lib.size}, opaque/unsafe/extern {s.odd}"
    IO.println h
    if !l.startsWith "#" then
      for t in nm p[0]! do if (env.find? t).any (· matches .thmInfo _) && !shown.contains t then body := body ++ (← pp t); shown := shown.insert t
      txt := txt ++ s!"\n==== {h}\n{body}"; lib := lib.append s.lib
  IO.println s!"file: {done.size - opens} lines, and {opens} lines open or namespace"
  let w := (lib.toList.filter fun n => !(env.find? n).any (· matches .thmInfo _) && !n.isInternalDetail && (env.getModuleIdxFor? n).any fun i => (`Mathlib).isPrefixOf env.header.moduleNames[i.toNat]!).map toString
  IO.FS.writeFile a[2]! (txt ++ s!"\n==== Mathlib definitions named ({w.length})\n" ++ " ".intercalate (w.mergeSort (· ≤ ·)) ++ "\n")
