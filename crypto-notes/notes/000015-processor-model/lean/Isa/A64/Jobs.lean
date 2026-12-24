import Isa.A64.AbiInfer
import Isa.A64.Layer
import Isa.Sym.Jobs
/-!
# Job files of AArch64 programs

The runner of `Sym/Jobs.lean` for AArch64 programs: an `entry` is a function under the procedure call standard
(`A64.inferEntry`), and its line in the contract file begins with `abi64`.  `layer` assumes the contract of
an AArch64 function on words (`A64.contract`; an argument `top:N` is its `top`); `routine`, whose contract is x86's, is refused.  Nothing here is trusted.
-/
namespace Isa.A64
open Isa Core X86 Sym

def runOnce64 (P : Parsed) (text : String) (only : String → Option (List Place))
    (old : Array Seg) (imports : List (String × Found) := []) (keep := false) :
    ExceptT String (StateM (Array String)) (Array Seg) := do
  set (#[] : Array String)
  let mut done : Array Seg := #[]
  let mut cur : Option (String × Req × Bool) := none
  let mut next := 0
  let mut join := false
  let mut ent : Option (List Arg × List String) := none
  for line in text.splitOn "\n" do
    let ws := (((line.splitOn "--").head!.splitOn " ").map (·.trimAscii.toString)).filter (!·.isEmpty)
    match ws, cur with
    | [], _ => pure ()
    | ["first", n], none => next ← nat n
    | "import" :: n :: _, none =>
      let some x := imports.lookup n | throw s!"import {n} was not read"
      done := done.push ⟨n, next, false, x, "", true⟩; next := next + 1
    | ["quiet", n, old], none =>
      let some d := done.find? (·.name == old) | throw s!"quiet {old}"
      done := done.push { d with name := n, ext := true, abi := "", x := { d.x with c := { d.x.c with pub := [] } } }
    | ["havoc", n, old], none =>
      let some d := done.find? (·.name == old) | throw s!"havoc {old}"
      let cells := d.x.c.regions.flatMap fun r => (List.range ((r.hi - r.lo) / 8)).map fun k => Place.cell r.base (r.lo / 8 + k)
      done := done.push ⟨n, next, false, ⟨{ (default : Job) with nArg := 0 }, d.x.c.havoc cells, ⟨0, [], cells.map fun _ => .c 0⟩, #[], none⟩, "", true⟩
      next := next + 1
    | "routine" :: _, none => throw "routine: not for AArch64 job files"
    | "routine_x86" :: n :: l :: r :: mx :: as, none =>
      let e ← findLabel P l
      let ps ← as.mapM fun a => match a.splitOn ":" with
        | ["w"] => pure Param.word
        | [k, m] => do pure (.buffer (← nat m) (k != "out") (k != "in"))
        | _ => throw s!"argument {a}"
      let c := routine P.prog.data.length e (noteStack P e) (← if mx == "-" then pure (expectedMx P.prog e) else (fun v => some (BitVec.ofNat 64 v)) <$> nat mx) ps (r == "status")
      let k := (ps.map Param.inputs).sum
      done := done.push ⟨n, next, false, ⟨{ (default : Job) with nArg := k }, c,
        ⟨k, [], (c.post.filter (·.2 matches .out _)).map fun _ => .c 0⟩, #[], none⟩, "", true⟩
      next := next + 1
    | "layer" :: n :: l :: st :: r :: mx :: as, none =>
      let e ← findLabel P l
      let bare := as.contains "bare"
      let top ← ((as.find? (·.startsWith "top:")).mapM fun a => nat (a.drop 4).toString : Except String _)
      let as := as.filter fun a => a != "bare" && !a.startsWith "top:"
      let g : Sig := ⟨e, ← (as.mapM parseArg : Except String _), ← (if st == "-" then pure (noteStack P e) else nat st : Except String Nat), false, false,
        ← if mx == "-" then pure (expectedFpcr P.prog e) else (fun v => some (BitVec.ofNat 64 v)) <$> nat mx, if bare then [rsp] else untouched P.prog e, none, []⟩      -- x86's rsp, which switches the executor's guard on
      let nD := P.prog.data.length
      let k := (g.places nD false).length
      let outs := List.replicate ((g.places nD true).length + if r == "status" then 1 else 0) (Atom.c 0)
      done := done.push ⟨n, next, false, ⟨{ (default : Job) with nArg := k }, A64.contract g nD (r == "status") (top.getD 0),
        ⟨k, [], outs⟩, #[], none⟩, "", true⟩
      next := next + 1
    | ["seg", n, l], none => cur := some (n, { entry := ← findLabel P l, only := only n }, false)
    | ["merge", n, l], none => cur := some (n, { entry := ← findLabel P l }, false); join := true
    | "entry" :: n :: l :: as, none =>
      cur := some (n, { entry := ← findLabel P l }, false); ent := some (← (as.mapM parseArg : Except String _), [])
    | ["apart"], some _ | ["keeps"], some _ | ["void"], some _ | ["public"], some _ => ent := ent.map fun e => (e.1, ws ++ e.2)
    | ["end"], some (n, rq, auto) =>
      if join then
        let r ← ExceptT.mk (pure ((inferJoin P.prog rq (next + 2) (next + 3)).mapError (s!"merge {n}: " ++ ·)))
        let aux (fn : Fn) : Found := { r.a with job := { r.a.job with uses := [] }, c := default, fn, probes := #[] }
        done := done ++ #[⟨n ++ "_1", next, false, r.a, "", false⟩, ⟨n ++ "_0", next + 1, false, r.b, "", false⟩,
          ⟨n ++ "_t", next + 2, false, aux r.t, "aux\n", false⟩, ⟨n ++ "_f", next + 3, false, aux r.e, "aux\n", false⟩,
          ⟨n, next + 4, false, { aux r.m with c := r.c }, "join\n", false⟩]
        cur := none; join := false; next := next + 5
        continue
      if let some (as, o) := ent then
        match A64.inferEntry P.prog rq.entry as (!o.contains "apart") (!o.contains "keeps") (!o.contains "void") rq.uses
          (match rq.stop with | .at i t => some (i, t) | .ret => none)
          (match rq.pre.lookup (.reg A64.fpcrLoc) with | some (.c v) => some v | _ => none)
          (if o.contains "keeps" then max rq.gap (noteStack P rq.entry) else rq.gap) (!o.contains "public") with
        | .ok (e, x1, x2) =>
          done := (done.push ⟨n ++ "_1", next, false, x1, "", false⟩).push ⟨n ++ "_2", next + 1, false, x2, A64.Entry.text64 n e, false⟩
          cur := none; ent := none; next := next + 2
          continue
        | .error e =>
          if !keep then throw s!"entry {n}: {e}"
          modify (·.push s!"entry {n}: {e}")
          cur := none; ent := none; next := next + 2
          continue
      let same := old.find? fun o => o.name == n && o.x.job.uses == rq.uses && o.x.like == rq.like &&
        (match rq.only with | some l => o.x.job.outs.all l.contains | none => true)
      match (match same with | some o => pure o.x | none => infer P.prog rq) with
      | .ok x => done := done.push ⟨n, next, auto, x, "", false⟩; cur := none; next := next + 1
      | .error e =>
        if !keep then throw s!"segment {n}: {e}"
        modify (·.push s!"segment {n}: {e}")
        cur := none; next := next + 1
    | ["out", "auto"], some (n, rq, _) => cur := some (n, rq, true)
    | l, some (n, rq, auto) =>
      match rq.line P (done.map fun d => (d.name, d.x.use d.f)) l with
      | .ok rq => cur := some (n, rq, auto)
      | .error e =>
        if !keep then throw s!"{n}: {e}"
        cur := some (n, { rq with entry := P.prog.code.length }, auto)   -- fails at its end
        modify (·.push s!"{n}: {e}")
    | l, none => throw s!"line outside a segment: {l}"
  return done

def runJobsM64 (P : Parsed) (text : String) (imports : List (String × Found)) (keep : Bool) :
    ExceptT String (StateM (Array String)) (Array Seg) := do
  let mut done ← runOnce64 P text (fun _ => none) #[] imports keep
  for _ in [0:20] do
    let cur := done
    let only (n : String) : Option (List Place) := do
      let d ← cur.find? (·.name == n)
      if !d.auto then none
      let js := cur.toList.flatMap fun e => if e.x.job.uses.any (·.f == d.f) then usedOuts e.x.fn d.f else []
      pure (js.eraseDups.filterMap (d.x.job.outs[·]?))
    if cur.all fun d => match only d.name with | some l => l.length == d.x.job.outs.length | none => true then break
    done ← runOnce64 P text only cur imports keep
  return done

def runJobs64 (P : Parsed) (text : String) (imports : List (String × Found) := []) : Except String (Array Seg) :=
  ((runJobsM64 P text imports false).run #[]).1

/-- `readImports` for AArch64 files. -/
def readImports64 (P : Parsed) (text : String) (dir : System.FilePath) : IO (List (String × Found)) := do
  let mut res := []
  for line in text.splitOn "\n" do
    let "import" :: n :: con :: seg :: files :=
      (((line.splitOn "--").head!.splitOn " ").map (·.trimAscii.toString)).filter (!·.isEmpty) | continue
    let p ← Core.readFiles (files.map fun (f : String) => (dir / f).toString) (a64 := true)
    let rs ← IO.ofExcept (readContracts (← IO.FS.readFile (dir / con)))
    let some r := rs.find? (·.name == seg) | throw (IO.userError s!"no contract {seg} in {con}")
    let L ← IO.ofExcept (findReloc p.prog P.prog)
    if !L.ok p.prog P.prog then throw (IO.userError s!"import {n}: the files are not part of the program: {repr L}")
    res := res ++ [(n, ⟨{ (default : Job) with nArg := r.job.nArg }, L.contract r.c,
      ⟨r.job.nArg, [], r.job.outs.map fun _ => .c 0⟩, #[], none⟩)]
  return res

end Isa.A64
