import Isa.Text
/-!
# A test of the parser against an assembler

The files are assembled and linked, the result is disassembled with line numbers, and each
disassembled instruction is read again.  It has to be the instruction that the parser found at
that line, with symbols at the same addresses; an instruction that can fall through has to be
followed by the next one of the program, with NOPs at most between them; data blocks have to hold
the same bytes and be aligned.  This is a test, not part of any proof.
-/
namespace Isa.X86.CrossCheck
open Core
open Std (HashMap)

def run (cmd : String) (args : Array String) : IO String := do
  let o ← IO.Process.output { cmd, args }
  if o.exitCode != 0 then throw (IO.userError s!"{cmd} {args}: {o.stderr}")
  pure o.stdout

def hex (s : String) : Option Nat := digits 16 s.toList

structure Dis where
  addr : Nat
  text : String
  file : Nat
  line : Nat
  deriving Inhabited

def isPad (t : String) : Bool :=
  t.startsWith "nop" || t.startsWith "data16" || t.startsWith "cs nop" || t.startsWith "xchgw  %ax,%ax" ||
  t.startsWith "xchg   %ax,%ax"

/-- Instructions whose two sources an assembler may exchange to get a shorter encoding. -/
def commutes : List VMn :=
  [.vpaddb, .vpaddw, .vpaddd, .vpaddq, .vpaddusb, .vpminub, .vpmaxub, .vpminud, .vpmuludq, .vpmuldq, .vpand, .vpor,
   .vpxor, .vandpd, .vorpd, .vxorpd, .vandps, .vorps, .vxorps, .vpcmpeqb, .vpcmpeqw, .vpcmpeqd, .vpcmpeqq,
   .vaddpd, .vmulpd, .vaddsd, .vmulsd, .vpmullw, .vpmulhw, .vpmulhuw, .vpmulhrsw, .vpmaddwd, .vpmulld, .vpminuw, .vpmaxuw]

/-- Symbols replaced by their addresses; symmetric operands in one order. -/
def normal (addr : Sym → Nat) (i : Instr) : Instr :=
  let i := { i with forPublic := false, evex := false, vex := false }
  let ops : List Operand := i.ops.map fun
    | .mem m => match m.sym with
      | some s => Operand.mem { m with sym := some (.code 0), disp := m.disp + BitVec.ofNat 64 (addr s) }
      | none => .mem m
    | .label s => .label (.code (addr s))
    | o => o
  match i.mn, ops with
  | .s .xchg, [.r 0 16, .r 0 16] => { mn := .s .nop }
  | .s .repStosq, _ => { mn := i.mn }
  | .s .xchg, [.r a w, .r b u] | .s .test, [.r a w, .r b u] =>
    { i with ops := if a ≤ b then ops else [.r b u, .r a w] }
  | .v m, [d, .v a w, .v b u] => { i with ops := if a ≤ b || !commutes.contains m then ops else [d, .v b u, .v a w] }
  | _, _ => { i with ops }

/-- Read a line of the disassembly; addresses become symbols "A" + hexadecimal digits. -/
def readDis (t : String) : P Instr := do
  let (body, note) := match t.splitOn "#" with
    | [b, n] => (b, n)
    | _ => (t, "")
  let body := ((body.splitOn "<").head!).replace ".s " " "
  let words := (body.splitOn " ").filter (· != "")
  let body :=
    if words.head!.startsWith "j" || words.head!.startsWith "call" then
      match words with
      | [m, a] => if (hex a).isSome then s!"{m} A{a}" else body
      | _ => body
    else body
  let body := match body.splitOn "(%rip)" with
    | [a, b] =>
      let keep := (a.toList.reverse.dropWhile fun (c : Char) => c.isAlphanum || c == '-').reverse
      let target := ((note.splitOn " ").filter (· != "")).head!
      s!"{String.ofList keep}A{target}(%rip){b}"
    | _ => body
  -- negative displacements without a base are printed as 64-bit numbers
  let body := match body.splitOn "(," with
    | [a, b] =>
      let ds := (a.toList.reverse.takeWhile Char.isAlphanum).reverse
      match parseNat ds with
      | some v => if v ≥ 2 ^ 63 then s!"{String.ofList (a.toList.take (a.length - ds.length))}-{2 ^ 64 - v}(,{b}" else body
      | none => body
    | _ => body
  let body := if words == ["rep", "stosq", "%rax,%es:(%rdi)"] || words == ["rep", "stos", "%rax,%es:(%rdi)"] then "rep stosq" else body
  (← parseRaw true body.toList).resolve fun n =>
    if n == "." then pure (.code 0, 0) else
    match hex (String.ofList (n.toList.drop 1)) with
    | some a => pure (.code a, 0)
    | none => throw n

def falls (i : Instr) : Bool := !(i.mn == .s .jmp || i.mn == .s .ret || i.mn == .s .ud)

/-- What a linked file holds. -/
structure Image where
  dis : Array Dis                       -- the code, with the file and line of each instruction
  syms : HashMap String (List Nat)      -- the addresses of labels, in the order of the files
  segs : List (Nat × Nat × Nat)         -- what is loaded and not writable: address, offset in the file, size
  bytes : ByteArray
  stripped : Bool := false              -- the linker has left out what nothing refers to
  tables : Bool := false                -- data lies among the code

def Image.at (m : Image) (a n : Nat) : Option Nat :=
  (m.segs.find? fun (va, _, fs) => va ≤ a && a + n ≤ va + fs).map fun (va, off, _) => off + (a - va)

/-- The differences between the program and the image; the numbers of instructions and of bytes compared. -/
def compare (paths : List String) (r : Parsed) (m : Image) (lenient : Bool) : Nat × Nat × List String := Id.run do
  let (dis, syms, bytes) := (m.dis, m.syms, m.bytes)
  let mut errs : Array String := #[]
  let code := r.prog.code.toArray
  let lines := r.lines.toArray
  -- pair instructions of the text with those of the object, line by line
  let mut byLine : HashMap (Nat × Nat) (List Nat) := {}
  for k in [0:dis.size] do
    let key := (dis[k]!.file, dis[k]!.line)
    if key.1 < paths.length then byLine := byLine.insert key (byLine.getD key [] ++ [k])
  let mut pos : Array (Option Nat) := #[]
  for i in [0:code.size] do
    match byLine.getD lines[i]! [] with
    | k :: rest =>
      if code[i]!.mn == .s .ud && !(dis[k]!.text.startsWith "ud2" || dis[k]!.text.startsWith "int3") then pos := pos.push none
      else pos := pos.push (some k); byLine := byLine.insert lines[i]! rest
    | [] =>
      -- an entry mark made by a macro has no line of its own: it stands before the next instruction
      pos := pos.push none
  for j in [0:code.size] do
    let i := code.size - 1 - j
    if pos[i]!.isNone && code[i]!.mn == .s .nop then
      if let some (some k) := pos[i + 1]? then
        if k > 0 && (dis[k - 1]!.text.startsWith "endbr64" || isPad dis[k - 1]!.text) then pos := pos.set! i (some (k - 1))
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
    | none => if (r.prog.data[j]!).size != 0 && !m.stripped then errs := errs.push s!"no symbol {n}"
  let addr : Sym → Nat
    | .code i => match pos[i]? with
      | some (some k) => dis[k]!.addr
      | _ => 0
    | .data j => blockAddr.getD j 0
  -- a jump to padding goes on to the instruction after it
  let paired : Std.HashSet Nat := pos.foldl (fun s k => match k with | some k => s.insert k | none => s) {}
  let mut after : HashMap Nat Nat := {}
  for j in [1:dis.size] do
    let k := dis.size - 1 - j
    if isPad dis[k]!.text && !paired.contains k then
      after := after.insert dis[k]!.addr (after.getD dis[k + 1]!.addr dis[k + 1]!.addr)
  let mut n := 0
  for i in [0:code.size] do
    let where_ := s!"{paths[lines[i]!.1]!}:{lines[i]!.2}"
    match pos[i]! with
    | none => if code[i]!.mn != .s .ud && !m.stripped then errs := errs.push s!"{where_}: not found in the object"
    | some k =>
      n := n + 1
      let d := dis[k]!
      if (m.at d.addr 1).isNone then errs := errs.push s!"{where_}: is in writable memory"
      match (if isPad d.text then pure { mn := .s .nop } else readDis d.text) with
      | .error e => errs := errs.push s!"{where_}: {d.text}: {e}"
      | .ok x =>
        let jump := d.text.startsWith "j"
        if normal (fun | .code a => if jump then after.getD a a else a | .data a => a) x != normal addr code[i]! then
          errs := errs.push s!"{where_}: differs from {d.text}"
      if falls code[i]! then
        if let some (some k') := pos[i + 1]? then
          -- GNU as jumps over long padding: to the next instruction, or to padding before it
          let over (d : Dis) := d.text.startsWith "jmp" && (hex (((d.text.splitOn " ").filter (· != "")).getD 1 "")).any fun a => after.getD a a == dis[k']!.addr
          let pads := (List.range (k' - k - 1)).all fun t => isPad dis[k + 1 + t]!.text || over dis[k + 1 + t]!
          if k' ≤ k || !pads || (code[i]!.mn == .s .call && k' != k + 1) then
            errs := errs.push s!"{where_}: is not followed by the next instruction"
        else if code[i + 1]?.any (·.mn != .s .ud) then errs := errs.push s!"{where_}: the next instruction is missing"
  -- code labels, and instructions of the object that the text does not have
  let mut seenCode : HashMap String Nat := {}
  for (name, i) in r.prog.labels do
    let c := seenCode.getD name 0
    seenCode := seenCode.insert name (c + 1)
    if let some a := (syms.getD name [])[c]? then
      let padded := match pos[i]? with
        | some (some k) => (List.range 8).any fun t =>
            t ≤ k && dis[k - t]!.addr == a && (List.range t).all fun v => isPad dis[k - 1 - v]!.text
        | _ => false
      if !padded then errs := errs.push s!"label {name} is not at its instruction"
    else if !lenient && !m.stripped then errs := errs.push s!"no symbol {name}"
  if !lenient && !m.tables then
    let mut used := Array.replicate dis.size false
    for k in pos do
      if let some k := k then used := used.set! k true
    for k in [0:dis.size] do
      if !used[k]! && !isPad dis[k]!.text && !dis[k]!.text.startsWith "int3" &&
          -- an assembler may jump over long padding
          !(dis[k]!.text.startsWith "jmp" && (dis[k + 1]?.any fun d => isPad d.text) && !used[k + 1]!) &&
          -- a linker may fill with zeros, and an odd one is read together with the padding after it
          !(dis[k + 1]?.any fun e => (m.at dis[k]!.addr (e.addr - dis[k]!.addr)).any fun o =>
            (List.range (e.addr - dis[k]!.addr)).all fun t => [0, 0x90, 0xcc].contains bytes[o + t]!) then
        errs := errs.push s!"the object has more: {dis[k]!.text}"
  let mut nb := 0
  let mut j := 0
  for d in r.prog.data do
    if let some a := blockAddr[j]? then
      if a % d.align != 0 then errs := errs.push s!"block {j} is not aligned"
      let ws := d.words.toArray
      match m.at a d.size with
      | some off =>
        nb := nb + d.size
        if !(List.range d.size).all fun o =>
            bytes[off + o]!.toNat == (ws[o / 8]!.toNat >>> (8 * (o % 8))) % 256 then
          errs := errs.push s!"block {j} holds other bytes"
      | none => if d.size != 0 then errs := errs.push s!"block {j} is not in read-only memory"
    else if d.size != 0 && !m.stripped then errs := errs.push s!"block {j} has no label"
    j := j + 1
  pure (n, nb, errs.toList)

/-- The segments of an ELF file that are loaded and not writable. -/
def elfSegments (exe : String) : IO (List (Nat × Nat × Nat)) := do
  let mut segs : List (Nat × Nat × Nat) := []
  for l in (← run "readelf" #["-lW", exe]).splitOn "\n" do
    if let "LOAD" :: off :: va :: _ :: fs :: _ :: flags := (l.splitOn " ").filter (· != "") then
      let h (s : String) := (parseNat s.toList).getD 0
      if !flags.any (·.contains 'W') then segs := (h va, h off, h fs) :: segs
  pure segs

/-- Returns the list of differences. -/
def check (cc : String) (flags : Array String) (paths : List String) (lenient : Bool) : IO (Nat × Nat × List String) := do
  let r ← readFiles paths lenient
  IO.FS.withTempDir fun dir => do
  let mut objs : Array String := #[]
  for p in paths do
    let o := (dir / s!"{objs.size}.o").toString
    let att := !lenient || looksAtt (← IO.FS.readFile p)
    let pre := if att then #[] else #["-masm=intel", "-Wa,-msyntax=intel,-mnaked-reg"]
    discard <| run cc (#["-g", "-c", "-Wa,-L", "-x", "assembler-with-cpp"] ++ flags ++ pre ++ #[p, "-o", o])
    objs := objs.push o
  let exe := (dir / "a.out").toString
  discard <| run "ld" (#["-static", "--unresolved-symbols=ignore-all", "-e", "0", "-o", exe] ++ objs)
  let mut dis : Array Dis := #[]
  let mut file := paths.length
  let mut line := 0
  for l in (← run "objdump" #["-dlz", "--no-show-raw-insn", "-M", "suffix", exe]).splitOn "\n" do
    if l.startsWith " " then
      if let a :: t := l.splitOn ":\t" then
        if let some a := hex (Str.str (Str.trim a.toList)) then
          dis := dis.push ⟨a, Str.str (Str.trim (":\t".intercalate t).toList), file, line⟩
    else if l.startsWith "/" || l.startsWith "." then
      if let [p, n] := ((l.splitOn " ").head!).splitOn ":" then
        if let some n := n.toNat? then
          file := (paths.findIdx? fun q => p.endsWith q || q.endsWith p).getD paths.length
          line := n
  -- symbols, for the data blocks; local names are per file, so take them per object in link order
  let mut odd : Array String := #[]
  let mut syms : HashMap String (List Nat) := {}
  for l in (← run "nm" #["-p", exe]).splitOn "\n" do
    if let [a, ty, n] := l.splitOn " " then
      if !["T", "t", "R", "r"].contains ty && (r.prog.labels.lookup n).isSome then odd := odd.push n
      syms := syms.insert n (syms.getD n [] ++ [(hex a).getD 0])
  let (n, nb, errs) := compare paths r { dis, syms, segs := ← elfSegments exe, bytes := ← IO.FS.readBinFile exe } lenient
  pure (n, nb, odd.toList.map (s!"symbol {·} is not plain code or read-only data") ++ errs)

/-- `xcheck --read LIST`: reads each group of files named on a line of LIST (paths separated by spaces), as the
certificates read them, and prints those that the parser refuses. -/
def readGroups (list : String) : IO UInt32 := do
  let mut bad := 0
  let mut n := 0
  for line in ← IO.FS.lines list do
    let fs := (line.splitOn " ").filter (· != "")
    if fs.isEmpty then continue
    n := n + 1
    try discard (readFiles fs false)
    catch e => bad := bad + 1; IO.println s!"REFUSED {line}: {(toString e).take 300}"
  IO.println s!"{n} groups read, {bad} refused"
  pure (if bad == 0 then 0 else 1)

/-- `xcheck [--lenient] [--each] [--cc=COMPILER] [compiler flags] FILES` -/
def main (args : List String) : IO UInt32 := do
  if let ["--read", list] := args then return ← readGroups list
  let files := args.filter (!·.startsWith "-")
  let cc := ((args.find? (·.startsWith "--cc=")).map fun a => String.ofList (a.toList.drop 5)).getD "gcc"
  let flags := (args.filter fun a => a.startsWith "-" && !a.startsWith "--").toArray
  let mut rc : UInt32 := 0
  for g in (if args.contains "--each" then files.map ([·]) else [files]) do
    try
      let (n, b, es) ← check cc flags g (args.contains "--lenient")
      IO.println s!"{g}: {n} instructions, {b} bytes of data compared, {es.length} differences"
      for e in es.take 5 do IO.println ("  " ++ e)
      if !es.isEmpty then rc := 1
    catch e => IO.println s!"{g}: FAILED {(toString e).take 300}"; rc := 1
  pure rc

end Isa.X86.CrossCheck
