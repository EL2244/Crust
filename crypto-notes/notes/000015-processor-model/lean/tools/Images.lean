import Isa.X86.CrossCheck
import Isa.Link
/-! `images x86|a64 NAME OUT.lean PREFIX FLAGS.. -- FILE..`: assembles and links the files with the GNU tools PREFIXgcc, PREFIXld, and writes the module that defines
`NAME.object`, the bytes of the code with holes where it names data and the place of each instruction of the text, and `NAME.linked`, what this link chose.  It compares the data with those of the text, and reports the instructions that `Link.row` refuses. -/
open Isa Isa.Core Isa.X86.CrossCheck Std

def pieces (name ty : String) (xs : List String) : String := Id.run do
  let n := (xs.length + 255) / 256
  let mut out := ""
  for i in [0:n] do out := out ++ s!"def {name}{i} : List {ty} := [{", ".intercalate ((xs.drop (256 * i)).take 256)}]\n"
  return out ++ s!"def {name} : List {ty} := " ++ (List.range n).foldr (fun i r => s!"{name}{i} ++ ({r})") "[]" ++ "\n"

def main (args : List String) : IO UInt32 := do
  let arch :: name :: out :: pre :: rest := args | throw (IO.userError "arguments")
  let (flags, paths) := (rest.takeWhile (· != "--"), (rest.dropWhile (· != "--")).drop 1)
  let a64 := arch == "a64"
  let r ← readFiles paths (a64 := a64)
  IO.FS.withTempDir fun dir => do
  let mut objs : Array String := #[]
  for p in paths do
    let o := (dir / s!"{objs.size}.o").toString
    discard <| run (pre ++ "gcc") (#["-g", "-c", "-Wa,-L", "-x", "assembler-with-cpp"] ++ flags ++ #[p, "-o", o])
    objs := objs.push o
  let exe := (dir / "a.out").toString
  IO.FS.writeFile (dir / "l.ld") ("SECTIONS { . = 0x400000; .text : { *(.text .text.*) } " ++ (if a64 then "=0x1f2003d5" else "") ++ " . = ALIGN(4096); .rodata : { *(.rodata .rodata.*) } /DISCARD/ : { *(.note*) *(.eh_frame) } }")
  discard <| run (pre ++ "ld") (#["-static", "-e", "0", "--unresolved-symbols=ignore-all", "-T", (dir / "l.ld").toString, "-o", exe] ++ objs)
  discard <| run (pre ++ "objcopy") #["-O", "binary", "-j", ".text", exe, exe ++ ".bin"]
  let bin ← IO.FS.readBinFile (exe ++ ".bin")
  let mut byLine : HashMap (Nat × Nat) (List (Nat × String)) := {}
  let mut starts : Array Nat := #[]
  let mut file := paths.length
  let mut line := 0
  for l in (← run (pre ++ "objdump") #["-dlz", "--no-show-raw-insn", exe]).splitOn "\n" do
    if l.startsWith " " then
      if let a :: t := l.splitOn ":\t" then
        if let some a := hex a.trimAscii.toString then
          byLine := byLine.insert (file, line) (byLine.getD (file, line) [] ++ [(a - 0x400000, ":\t".intercalate t)]); starts := starts.push (a - 0x400000)
    else if let [p, n] := ((l.splitOn " ").head!).splitOn ":" then
      if let some n := n.toNat? then file := (paths.findIdx? fun q => p.endsWith q || q.endsWith p).getD paths.length; line := n
  let mut syms : HashMap String Nat := {}
  for l in (← run (pre ++ "nm") #[exe]).splitOn "\n" do
    if let [a, _, n] := l.splitOn " " then syms := syms.insert n ((hex a).getD 0)
  let code := r.prog.code.toArray
  let lines := r.lines.toArray
  let entry : HashMap Nat String := r.prog.labels.foldl (fun m (n, k) => m.insert k n) {}
  let mut pos : Array Nat := #[]
  for i in [0:code.size] do
    let after := fun (_ : Unit) => (starts.find? (pos.back?.getD 0 < ·)).getD bin.size      -- a trap without bytes: behind the instruction before
    match byLine.getD lines[i]! [] with
    | (a, t) :: q =>
      if code[i]!.mn == .s .ud && !(t.startsWith "ud2" || t.startsWith "int3") then pos := pos.push (after ())
      else pos := pos.push a; byLine := byLine.insert lines[i]! (if code[i]!.mn matches .a (.adr _) then q.drop 1 else q)
    | [] => pos := pos.push (if code[i]!.mn == .s .ud then after () else syms.getD (entry.getD i "") 0 - 0x400000)
  pos := pos.push (max bin.size (pos.back! + 1))
  let mut dat := Array.replicate r.prog.data.length 0
  for (n, j, o) in r.dataLabels do
    let some a := syms[n]? | throw (IO.userError s!"no symbol {n}")
    dat := dat.set! j (a - o - 0x400000)
  discard <| run (pre ++ "objcopy") #["-O", "binary", exe, exe ++ ".all"]
  let all ← IO.FS.readBinFile (exe ++ ".all")
  for (d, a) in r.prog.data.zip dat.toList do
    let w := d.words.toArray
    unless (List.range d.size).all fun k => all[a + k]?.map (·.toBitVec) == some (byteOf [w.getD (k / 8) 0] (k % 8)) do throw (IO.userError s!"other data at {a}")
  let bytes := bin.toList.map (·.toBitVec)
  let I : Isa.Image := ⟨a64, bytes, pos.toList, (dat.toList.map (BitVec.ofNat 64)).zip r.prog.data⟩
  unless Link.fits I 4096 do throw (IO.userError "the data do not fit")
  let mut bad := 0
  let texts ← paths.toArray.mapM fun (p : String) => IO.FS.lines p
  let mut holes : Array Nat := #[]      -- places of the fields that name data
  let mut ws := bytes.drop pos[0]!
  for i in [0:code.size] do
    let ok := fun o => (Link.row I o code[i]! pos[i]! pos[i + 1]! ws).any (·.all (·.ok I))
    unless ok Observer.standard do
      bad := bad + 1
      let kind := if ok [] then "PUBLIC" else if (Link.decode a64 ws).isNone then "UNREAD" else "DIFFERS"
      let text := texts[lines[i]!.1]![lines[i]!.2 - 1]!.trimAscii
      IO.println s!"{kind}\t{text}\t{String.join ((ws.take (min 24 (pos[i + 1]! - pos[i]!))).map (·.toHex))}\t{i}"
    if let (some (y, n), true) := (Link.decode a64 ws, Link.names code[i]! (· matches .data _)) then
      if a64 then holes := holes ++ #[pos[i]!, pos[i]! + 4]
      else for o in y.ops do
        if let .mem m := o then
          let field := (List.range 4).map fun k => m.disp.extractLsb' (8 * k) 8
          holes := holes.push (pos[i]! + ((List.range (n - 3)).find? fun k => 2 ≤ k && (ws.drop k).take 4 == field).getD 0)
    ws := if pos[i]! ≤ pos[i + 1]! then ws.drop (pos[i + 1]! - pos[i]!) else bytes.drop pos[i + 1]!
  for k in [0:((← IO.getEnv "FAULTS").bind (·.toNat?)).getD 0] do      -- the control: one bit of an instruction, or of the no-ops behind it, is changed
    let i := k * 7919 % code.size
    let a := pos[i]! + k * 31 % (pos[i + 1]! - pos[i]!)
    let J := { I with bytes := bytes.modify a (· ^^^ 1 <<< (k % 8)) }
    if (Link.row J Observer.standard code[i]! pos[i]! pos[i + 1]! (J.bytes.drop pos[i]!)).any (·.all (·.ok J)) then
      IO.println s!"ACCEPTED\t{texts[lines[i]!.1]![lines[i]!.2 - 1]!.trimAscii}\tbyte {a - pos[i]!} bit {k % 8}"
  let n := (code.size + 511) / 512
  let mut text := s!"import Isa.LinkHoles\n/-! # Written by tools/Images.lean -/\nnamespace {name}\nopen Isa Isa.Link\nset_option maxRecDepth 100000\n" ++
    pieces "labels" "Nat" (pos.toList.map toString)
  let mut words : List String := []
  for j in [0:n] do
    let (lo, hi) := (if j == 0 then 0 else pos[512 * j]!, if j + 1 == n then bin.size else pos[512 * (j + 1)]!)
    let num (a k : Nat) : Nat := (List.range k).foldr (fun i r => 256 * r + bin[a + i]!.toNat) 0
    let hs := (holes.filter fun h => lo ≤ h && h < hi).toList
    words := words ++ [toString (hs.map (num · 4))]
    text := text ++ s!"def piece{j} : List (BitVec 8) × List Nat := (unpack {(List.range ((hi - lo) / 16)).map fun i => num (lo + 16 * i) 16} " ++
      s!"{(List.range ((hi - lo) % 16)).map fun i => num (hi - (hi - lo) % 16 + i) 1}, {(hs.zip (lo :: hs.map (· + 4))).map fun h => h.1 - h.2})\n"
  IO.FS.writeFile out <| text ++
    s!"/-- {n} pieces of 512 instructions -/\ndef object (p : Core.Program) : Object := ⟨{a64}, [{", ".intercalate ((List.range n).map (s!"piece{·}"))}], labels, p.data⟩\n" ++
    s!"def linked : Choice := (fun j => .ofNat 64 ({dat.toList}.getD j 0), fun j k => .ofNat 32 (([{", ".intercalate words}].getD j []).getD k 0))\nend {name}\n"
  IO.println s!"{name}: {code.size} instructions, {bin.size} bytes, {bad} refused"
  return if bad == 0 then 0 else 1
