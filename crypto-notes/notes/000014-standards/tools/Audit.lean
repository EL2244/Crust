import Lean
/-!
`lean --run Audit.lean MODULE…` prints one line for each constant that the modules, or those of the note that
they import, declare and that `listed` keeps: its kind
(`theorem` or `definition`), name and module, and the operations in its body that give a default where the
text gives nothing. It fails if a constant is an axiom, opaque, partial or unsafe, is replaced in compiled
code without proof, or rests on an axiom other than Lean's three.
-/
open Lean

def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The first axiom outside `allowed` under `c`. The state holds the constants already visited. -/
partial def badAxiom (env : Environment) (c : Name) : StateM NameSet (Option Name) := do
  if (← get).contains c then return none
  modify (·.insert c)
  let some info := env.find? c | return some c
  if info.isAxiom then return if allowed.contains c then none else some c
  let ctors := if let .inductInfo i := info then i.ctors.toArray else #[]
  for d in info.getUsedConstantsAsSet.toArray ++ ctors do
    if let some a ← badAxiom env d then return some a
  return none

/-- Which of these operations the body of `c`, or of an auxiliary definition under its name, applies. -/
def defaults (env : Environment) (c : Name) (body : Expr) : List String :=
  let aux := body.getUsedConstants.toList.filter c.isPrefixOf |>.filterMap fun d => do
    let .defnInfo v ← env.find? d | none
    some v.value
  let uses (p : Expr → Bool) := (body :: aux).any fun e => (e.find? p).isSome
  let named (s : List String) := uses fun
    | .const (.str p t) _ => s.contains t && p != ``OfNat && p != ``Int
    | _ => false
  let on (op : Name) (types : List Name) :=
    uses fun x => x.isAppOfArity op 6 && types.any (x.getArg! 0).isConstOf
  [("index", named ["getElem!", "getD", "get!", "headD", "head!", "getLastD", "getLast!", "default"]),
   ("cut", named ["take", "drop", "extract", "zip", "zipWith", "setWidth", "ofNat", "set!", "setIfInBounds"]),
   ("toNat", uses (·.isConstOf ``Int.toNat)),
   ("sub", on ``HSub.hSub [``Nat]), ("div", uses (·.isAppOfArity ``HDiv.hDiv 6)),
   ("inv", uses (·.isAppOfArity ``Inv.inv 3))
  ].filterMap fun (s, b) => if b then some s else none

/-- Written by hand, and neither notation nor an instance nor a part of a structure. -/
def listed (env : Environment) (info : ConstantInfo) : Bool :=
  (declRangeExt.find? env info.name).isSome && !isPrivateName info.name && !info.isCtor && !env.isProjectionFn info.name &&
  !info.name.components.any (fun c => c.toString.startsWith "inst" && (c.toString.toList[4]?.any (·.isUpper))) && !info.type.getAppFn.constName?.any (`Lean).isPrefixOf

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let mods := args.toArray.map String.toName
  let env ← importModules (mods.map ({module := ·})) {} (loadExts := true)
  let mut seen : NameSet := {}
  let mut ok := true
  for m in env.header.moduleNames.filter fun m => mods.contains m || [`Standards, `Theorems].contains m.getRoot do
    for info in env.header.moduleData[(env.getModuleIdx? m).get!]!.constants do
      let c := info.name
      -- The compiler's own copy of a definition by well-founded recursion or partial_fixpoint.
      if let .str _ "_unsafe_rec" := c then continue
      let (ax, seen') := (badAxiom env c).run seen
      seen := seen'
      let faults := [("opaque", info matches .opaqueInfo _), ("partial", info.isPartial), ("unsafe", info.isUnsafe),
        ("implemented_by", (Compiler.getImplementedBy? env c).isSome), ("extern", isExtern env c),
        (s!"axiom {ax.getD .anonymous}", ax.isSome)].filter (·.2)
      for (f, _) in faults do IO.eprintln s!"{c}: {f}"; ok := false
      if listed env info then
        let d := if let .defnInfo v := info then defaults env c v.value else []
        IO.println s!"{if info.isTheorem then "theorem" else "definition"}\t{c}\t{m}\t{",".intercalate d}"
  return if ok then 0 else 1
