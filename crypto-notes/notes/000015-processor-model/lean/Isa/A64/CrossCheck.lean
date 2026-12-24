import Isa.Text
import Isa.Run
import Isa.X86.CrossCheck
/-!
# A test of the AArch64 parser against an assembler

The files are assembled and linked, the result is disassembled with line numbers and without aliases, and each
disassembled instruction is read again.  It has to mean what the parser found at that line: both are run on the
same random states (with the symbols at their addresses), and the states, next addresses and accesses have to
agree.  `FASTP_ADR` is the pair adrp and add; its address is compared with the symbol's.  An instruction that can
fall through has to be followed by the next one of the program, with NOPs at most between them; code labels have to
be at their instructions (or at the landing pad before them), functions have to begin with `bti c`, and data blocks have to hold the same bytes and be aligned.  This is a test, not part of
any proof.
-/
namespace Isa.A64.CrossCheck
open Core X86 X86.CrossCheck
open Std (HashMap)

structure Dis where
  addr : Nat
  text : String
  file : Nat
  line : Nat
  deriving Inhabited

def isPad (t : String) : Bool := t == "nop" || t.startsWith "hint\t#0x0" || t == "hint #0x0"

/-- A disassembled line as our text: tabs to spaces, branch targets as symbols `A` + hexadecimal address, comments
dropped. -/
def cleanDis (t : String) : String :=
  let t := (t.splitOn "//").head!.trimAscii.toString
  let t := t.replace "\t" " "
  -- "<sym>" after an address
  let t := (t.splitOn " <").head!
  let ws := (t.splitOn " ").filter (· != "")
  match ws.getLast? with
  | some a =>
    let mn := ws.head!
    if (mn == "b" || mn == "bl" || mn.startsWith "b." || mn == "cbz" || mn == "cbnz" || mn == "tbz" || mn == "tbnz") && (hex a).isSome then
      t.dropEnd a.length |>.toString |> (· ++ "A" ++ a)
    else t
  | none => t

def readDis (t : String) (vl : Nat := 0) : P Instr := do
  let t := cleanDis t
  if t == "hint #0x22" then return { mn := .a .nop }
  (← A64.parseRaw t.toList vl).resolve fun n =>
    if n == "." then pure (.code 0, 0) else
    match hex (String.ofList (n.toList.drop 1)) with
    | some a => pure (.code a, 0)
    | none => throw n

/-- A word from a seed and a number, mixed as in SplitMix64. -/
def mix (s i : Nat) : W :=
  let z := BitVec.ofNat 64 (s * 0x9e3779b97f4a7c15 + i * 0xbf58476d1ce4e5b9 + 0x94d049bb133111eb)
  let z := (z ^^^ (z >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  z ^^^ (z >>> 31)

def stateOf (seed : Nat) (rip : W) : State :=
  { reg := fun l => if l == spLoc && seed % 2 == 0 then mix seed l &&& ~~~15 else
      if 16 ≤ l && l < 20 then mix seed l &&& 1 else if l == fpcrLoc then 0 else
      -- in every other state doubles between 1 and 2, on which floating point has a meaning
      if seed % 2 == 1 && 32 ≤ l && (l - 32) % 8 < 4 then (mix seed l >>> 12) ||| 0x3ff0000000000000 else mix seed l
    mem := fun a => (mix (seed + 7) a.toNat).setWidth 8
    rip }

/-- Both instructions are the same, or do the same on a few states. -/
def agree (a b : Instr) (symA symB : Sym → W) (rip nx : W) : Bool :=
  (a.mn == b.mn && a.ops.isEmpty && b.ops.isEmpty) || !(a.mn matches .a (.barrier _)) && !(b.mn matches .a (.barrier _)) &&
  match Core.sem a, Core.sem b with
  | some μ, some ν => (List.range 12).all fun seed =>
      let s := stateOf seed rip
      let u : Loc → W := fun l => mix (seed + 3) l
      match μ.step symA nx u s, ν.step symB nx u s with
      | some (s1, e1), some (s2, e2) =>
          decide (e1 = e2) && s1.rip == s2.rip && (List.range 288).all (fun l => s1.reg l == s2.reg l) &&
          (List.range (e1.size + 16)).all fun o => s1.mem (e1.addr + BitVec.ofNat 64 o) == s2.mem (e1.addr + BitVec.ofNat 64 o)
      | none, none => true
      | _, _ => false
  | none, none => true
  | _, _ => false

def falls (i : Instr) : Bool := !(i.mn == .a .b || i.mn == .a .ret || i.mn == .a .udf || i.mn == .s .ud)

def check (cc : String) (flags : Array String) (paths : List String) (vl : Nat := 0) : IO (Nat × Nat × List String) := do
  let r ← readFiles paths (a64 := true)
  IO.FS.withTempDir fun dir => do
  let mut objs : Array String := #[]
  for p in paths do
    let o := (dir / s!"{objs.size}.o").toString
    discard <| run cc (#["-g", "-c", "-Wa,-L", "-x", "assembler-with-cpp"] ++ flags ++ #[p, "-o", o])
    objs := objs.push o
  let exe := (dir / "a.out").toString
  let tool (t : String) : String := if cc.endsWith "gcc" then (cc.dropEnd 3).toString ++ t else t
  discard <| run (tool "ld") (#["-static", "--unresolved-symbols=ignore-all", "-e", "0", "-o", exe] ++ objs)
  let mut dis : Array Dis := #[]
  let mut file := paths.length
  let mut line := 0
  for l in (← run (tool "objdump") #["-dlz", "--no-show-raw-insn", "-M", "no-aliases", exe]).splitOn "\n" do
    if l.startsWith " " then
      if let a :: t := l.splitOn ":\t" then
        if let some a := hex (Str.str (Str.trim a.toList)) then
          dis := dis.push ⟨a, Str.str (Str.trim (":\t".intercalate t).toList), file, line⟩
    else if l.startsWith "/" || l.startsWith "." then
      if let [p, n] := ((l.splitOn " ").head!).splitOn ":" then
        if let some n := n.toNat? then
          file := (paths.findIdx? fun q => p.endsWith q || q.endsWith p).getD paths.length
          line := n
  let mut syms : HashMap String (List Nat) := {}
  for l in (← run (tool "nm") #["-p", exe]).splitOn "\n" do
    if let [a, _, n] := l.splitOn " " then
      syms := syms.insert n (syms.getD n [] ++ [(hex a).getD 0])
  let mut errs : Array String := #[]
  let code := r.prog.code.toArray
  let lines := r.lines.toArray
  let mut byLine : HashMap (Nat × Nat) (List Nat) := {}
  for k in [0:dis.size] do
    let key := (dis[k]!.file, dis[k]!.line)
    byLine := byLine.insert key (byLine.getD key [] ++ [k])
  -- instruction i of the text: the first instruction of the object on its line (FASTP_ADR takes two)
  let mut pos : Array (Option Nat) := #[]
  for i in [0:code.size] do
    match byLine.getD lines[i]! [] with
    | k :: rest =>
      if code[i]!.mn == .s .ud && !dis[k]!.text.startsWith "udf" then pos := pos.push none
      else
        pos := pos.push (some k)
        byLine := byLine.insert lines[i]! (if code[i]!.mn matches .a (.adr _) then rest.drop 1 else rest)
    | [] => pos := pos.push none
  for j in [0:code.size] do
    let i := code.size - 1 - j
    if pos[i]!.isNone && code[i]!.mn == .a .nop then
      if let some (some k) := pos[i + 1]? then
        if k > 0 && (dis[k - 1]!.text.startsWith "hint" || isPad dis[k - 1]!.text) then pos := pos.set! i (some (k - 1))
  let mut used := Array.replicate dis.size false
  for i in [0:code.size] do
    if let some k := pos[i]! then
      used := used.set! k true
      if code[i]!.mn matches .a (.adr _) then used := used.set! (k + 1) true
  -- the landing pad of FASTP_STATIC, which the parser passes over: at a label, NOPs at most before an instruction of the program
  let mut entries : HashMap Nat Unit := {}
  for (name, _) in r.prog.labels do
    for a in syms.getD name [] do entries := entries.insert a ()
  let mut landing : HashMap Nat Nat := {}
  for k in [0:dis.size] do
    if !used[k]! && cleanDis dis[k]!.text == "hint #0x22" && entries.contains dis[k]!.addr then
      if let some t := (List.range 9).find? fun t => used[k + 1 + t]?.getD true || !isPad dis[k + 1 + t]!.text then
        if used[k + 1 + t]?.getD false && dis[k + 1 + t]!.addr == dis[k]!.addr + 4 * (t + 1) then landing := landing.insert dis[k]!.addr dis[k + 1 + t]!.addr
  let pads : HashMap Nat Unit := dis.foldl (fun m d => if cleanDis d.text == "hint #0x22" then m.insert d.addr () else m) {}
  for p in paths do
    for l in (← IO.FS.readFile p).splitOn "\n" do
      if let k :: name :: _ := (l.trimAscii.toString.splitOn " ").filter (· != "") then
        if ["FASTP_FUNC", "FASTP_LOCAL", "FASTP_STATIC"].contains k && !(syms.getD name []).all pads.contains then
          errs := errs.push s!"{name} has no landing pad"
  let mut blockAddr : HashMap Nat Nat := {}
  let mut seen : HashMap String Nat := {}
  for (n, j, o) in r.dataLabels do
    let c := seen.getD n 0
    seen := seen.insert n (c + 1)
    match (syms.getD n [])[c]? with
    | some a =>
      if let some b := blockAddr[j]? then
        if b != a - o then errs := errs.push s!"label {n} is not at its offset"
      blockAddr := blockAddr.insert j (a - o)
    | none => if (r.prog.data[j]!).size != 0 then errs := errs.push s!"no symbol {n}"
  let addr : Sym → Nat
    | .code i => match pos[i]? with
      | some (some k) => dis[k]!.addr
      | _ => 0
    | .data j => blockAddr.getD j 0
  let mut n := 0
  for i in [0:code.size] do
    let where_ := s!"{paths[lines[i]!.1]!}:{lines[i]!.2}"
    match pos[i]! with
    | none => if code[i]!.mn != .s .ud then errs := errs.push s!"{where_}: not found in the object"
    | some k =>
      n := n + 1
      let d := dis[k]!
      if let .a (.adr t) := code[i]!.mn then
        -- adrp and add: the page and the low 12 bits
        let want := match code[i]!.ops with
          | [.mem m] => (m.sym.map fun s => addr s + m.disp.toNat).getD 0
          | _ => 0
        let page := (hex ((((cleanDis d.text).splitOn ", ").getD 1 "").trimAscii.toString)).getD 0
        let lo := match (cleanDis (dis[k + 1]?.map (·.text) |>.getD "")).splitOn "#" with
          | [_, v] => (parseNat v.trimAscii.toString.toList).getD 0
          | _ => 0
        if !(d.text.startsWith "adrp" && page + lo == want && page % 4096 == 0 && lo < 4096 &&
            ((cleanDis d.text).splitOn ", ").head! == s!"adrp x{t}") then
          errs := errs.push s!"{where_}: the address differs: {d.text} / {dis[k + 1]?.map (·.text)}"
      else
        match (if isPad d.text then pure { mn := .a .nop } else readDis d.text vl) with
        | .error e => errs := errs.push s!"{where_}: {d.text}: {e}"
        | .ok x =>
          let symA : Sym → W := fun s => BitVec.ofNat 64 (addr s)
          let symB : Sym → W := fun | .code a => BitVec.ofNat 64 (landing.getD a a) | .data _ => 0
          if !agree code[i]! x symA symB (BitVec.ofNat 64 d.addr) (BitVec.ofNat 64 (d.addr + 4)) then
            errs := errs.push s!"{where_}: differs from {d.text}"
      if falls code[i]! then
        if let some (some k') := pos[i + 1]? then
          let k1 := if code[i]!.mn matches .a (.adr _) then k + 1 else k
          let pads := (List.range (k' - k1 - 1)).all fun t => isPad dis[k1 + 1 + t]!.text || landing.contains dis[k1 + 1 + t]!.addr
          if k' ≤ k1 || !pads || (code[i]!.mn == .a .bl && k' != k1 + 1) then
            errs := errs.push s!"{where_}: is not followed by the next instruction"
  let mut seenCode : HashMap String Nat := {}
  for (name, i) in r.prog.labels do
    let c := seenCode.getD name 0
    seenCode := seenCode.insert name (c + 1)
    if let some a := (syms.getD name [])[c]? then
      let ok := match pos[i]? with
        | some (some k) => (List.range 12).any fun t =>
            t ≤ k && dis[k - t]!.addr == a && (List.range t).all fun v => isPad dis[k - 1 - v]!.text || dis[k - 1 - v]!.text.startsWith "hint"
        | _ => false
      if !ok then errs := errs.push s!"label {name} is not at its instruction"
    else errs := errs.push s!"no symbol {name}"
  for k in [0:dis.size] do
    if !used[k]! && !isPad dis[k]!.text && !landing.contains dis[k]!.addr && !dis[k]!.text.startsWith "udf" then
      errs := errs.push s!"the object has more: {dis[k]!.text}"
  let bytes ← IO.FS.readBinFile exe
  let mut segs : List (Nat × Nat × Nat) := []
  for l in (← run (tool "readelf") #["-lW", exe]).splitOn "\n" do
    if let "LOAD" :: off :: va :: _ :: fs :: _ := (l.splitOn " ").filter (· != "") then
      let h (s : String) := (parseNat s.toList).getD 0
      segs := (h va, h off, h fs) :: segs
  let mut nb := 0
  let mut j := 0
  for d in r.prog.data do
    if let some a := blockAddr[j]? then
      if a % d.align != 0 then errs := errs.push s!"block {j} is not aligned"
      let ws := d.words.toArray
      match segs.find? fun (va, _, fs) => va ≤ a && a + d.size ≤ va + fs with
      | some (va, off, _) =>
        nb := nb + d.size
        if !(List.range d.size).all fun o =>
            bytes[off + (a - va) + o]!.toNat == (ws[o / 8]!.toNat >>> (8 * (o % 8))) % 256 then
          errs := errs.push s!"block {j} holds other bytes"
      | none => if d.size != 0 then errs := errs.push s!"block {j} is not in the object"
    else if d.size != 0 then errs := errs.push s!"block {j} has no label"
    j := j + 1
  pure (n, nb, errs.toList)

/-- `xcheck64 [--each] [--cc=COMPILER] [--vl=N] [compiler flags] FILES` (N: the SVE vector length that the files state) -/
def main (args : List String) : IO UInt32 := do
  let files := args.filter (!·.startsWith "-")
  let cc := ((args.find? (·.startsWith "--cc=")).map fun a => String.ofList (a.toList.drop 5)).getD "aarch64-linux-gnu-gcc"
  let flags := (args.filter fun a => a.startsWith "-" && !a.startsWith "--").toArray
  let vl := ((args.find? (·.startsWith "--vl=")).bind fun a => some ((String.ofList (a.toList.drop 5)).toNat?.getD anyVl)).getD 0
  let mut rc : UInt32 := 0
  for g in (if args.contains "--each" then files.map ([·]) else [files]) do
    try
      let (n, b, es) ← check cc flags g vl
      IO.println s!"{g}: {n} instructions, {b} bytes of data compared, {es.length} differences"
      for e in es.take 8 do IO.println ("  " ++ e)
      if !es.isEmpty then rc := 1
    catch e => IO.println s!"{g}: FAILED {(toString e).take 300}"; rc := 1
  pure rc

end Isa.A64.CrossCheck
