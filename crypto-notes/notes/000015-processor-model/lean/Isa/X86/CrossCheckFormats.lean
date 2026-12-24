import Isa.X86.CrossCheck
/-!
# The same test for ELF shared libraries, PE/COFF and Mach-O

The parser takes the macros of `fastp_asm.h` as markers.  Here the files are assembled for each object format, with
its macros, and linked into a library, which is compared with the program as in `CrossCheck`.  A second build, from copies
of the files with a symbol before each instruction, says where to look; all that is compared is read from the first.
Besides: a C caller finds each function under the name of its format; only `FASTP_FUNC` names are exported (ELF,
Mach-O); the loader changes neither code nor data; no section may be folded or dropped as a COMDAT.

`--rustc` assembles as the crate does: no preprocessor, all files in one unit.  On Mach-O the linker may then move or drop
the piece between two symbols (an atom), so `atoms` looks in the text for code that falls into the next atom and for
blocks of data that an atom boundary cuts, or whose alignment rests on the place of an atom with less.
This is a test, not part of any proof.
-/
namespace Isa.X86.CrossCheck
open Core
open Std (HashMap HashSet)

inductive Format | elf | coff | macho
  deriving DecidableEq

structure Setup where
  format : Format
  cc : String
  flags : Array String
  target : String
  lld : Option String       -- LLVM's linker, else GNU ld
  rustc : Bool
  strip : Bool              -- the linker drops what nothing refers to
  only : List String        -- the names to export, if not all

def words (l : String) : List String := (l.split Char.isWhitespace).toList.map (·.toString) |>.filter (· != "")

/-- The labels that a file defines: kind (the macro, or ""), name and line. -/
def labelsOf (text : String) : Array (String × String × Nat) := Id.run do
  let mut out := #[]
  let mut inside := false
  for (line, l) in (text.splitOn "\n").zipIdx 1 do
    let (s, c) := stripComments inside line.toList
    inside := c
    let mut s := Str.trim s
    for _ in [0:4] do
      let w := s.takeWhile isSymChar
      if !w.isEmpty && (s.drop w.length).head? == some ':' then
        out := out.push ("", Str.str w, l); s := Str.trim (s.drop (w.length + 1))
    if let [k, n] := words (Str.str s) then
      if ["FASTP_FUNC", "FASTP_LOCAL", "FASTP_STATIC", "FASTP_DATA"].contains k then out := out.push (k, n, l)
  return out

/-- The text with a symbol `xc.F.L` at each instruction and `xl.F.K` at each label.  On Mach-O these are further entries,
which start no atom; as private externals they come after the symbols that do.  LLVM 18 wants them as further names of
temporary labels (`indirect`), which takes too long in one large unit. -/
def marked (macho indirect : Bool) (f : Nat) (text : String) (lines : HashSet Nat) : String := Id.run do
  let entry (a : String) := if macho then s!".globl {a}; .private_extern {a}; .alt_entry {a}; " else ""
  let mut before : HashMap Nat String := {}
  let mut tail := ""
  let labels := (labelsOf text).zipIdx.map fun ((kind, n, l), k) => (s!"xl.{f}.{k}", if kind == "" then "" else n, l)
  for (a, n, l) in lines.toArray.map (fun l => (s!"xc.{f}.{l}", "", l)) ++ labels do
    if n != "" then tail := tail ++ entry a ++ s!".set {a}, {n}\n"
    else if indirect then before := before.insert l (before.getD l "" ++ s!"L{a}: "); tail := tail ++ entry a ++ s!".set {a}, L{a}\n"
    else before := before.insert l (before.getD l "" ++ entry a ++ s!"{a}: ")
  let mut out := ""
  for (line, l) in (text.splitOn "\n").zipIdx 1 do out := out ++ before.getD l "" ++ line ++ "\n"
  return out ++ tail

def le (b : ByteArray) (o n : Nat) : Nat := (List.range n).foldr (fun j a => b[o + j]!.toNat + 256 * a) 0
def cstr (b : ByteArray) (o max : Nat) : String := Id.run do
  let mut s := ""
  for j in [0:max] do
    if o + j ≥ b.size || b[o + j]! == 0 then break
    s := s.push (Char.ofNat b[o + j]!.toNat)
  return s

structure Symbol where
  name : String
  addr : Nat
  exported : Bool

structure Linked where
  segs : List (Nat × Nat × Nat)
  syms : Array Symbol
  text : String                 -- the disassembly
  errs : List String

def disassemble (f : String) : IO String := run "objdump" #["-dz", "--no-show-raw-insn", "-M", "suffix", f]

def nm (args : Array String) : IO (Array (String × String × Nat)) := do
  pure <| ((← run "nm" args).splitOn "\n").toArray.filterMap fun l =>
    if let [a, ty, n] := l.splitOn " " then (hex a).map (n, ty, ·) else none

/-- A 64-bit Mach-O library, read from its bytes.  Its code is put into an ELF file for the disassembler. -/
def readMachO (dir : System.FilePath) (file : String) (code : Bool) : IO Linked := do
  let b ← IO.FS.readBinFile file
  let mut o := 32
  let mut segs := []
  let mut syms := #[]
  let mut errs := []
  let mut text := (0, 0, 0)
  for _ in [0:le b 16 4] do
    let cmd := le b o 4
    if cmd == 0x19 then
      if (le b (o + 56) 4 ||| le b (o + 60) 4) &&& 2 == 0 then segs := (le b (o + 24) 8, le b (o + 40) 8, le b (o + 48) 8) :: segs
      for s in [0:le b (o + 64) 4] do
        let p := o + 72 + 80 * s
        if cstr b p 16 == "__text" then text := (le b (p + 32) 8, le b (p + 48) 4, le b (p + 40) 8)
        else if le b (p + 64) 4 &&& 0x80000400 != 0 then errs := s!"code in section {cstr b p 16}" :: errs
    else if cmd == 2 then
      for s in [0:le b (o + 12) 4] do
        let p := le b (o + 8) 4 + 16 * s
        let ty := le b (p + 4) 1
        if ty &&& 0xe0 == 0 && ty &&& 0xe == 0xe then
          syms := syms.push ⟨cstr b (le b (o + 16) 4 + le b p 4) 999, le b (p + 8) 8, ty &&& 0x11 == 1⟩
        else if ty &&& 0xe0 == 0 && ty &&& 0xe == 0 then errs := s!"undefined: {cstr b (le b (o + 16) 4 + le b p 4) 999}" :: errs
    else if cmd == 0x80000022 || cmd == 0x22 then
      if [12, 20, 28, 36].any (fun k => le b (o + k) 4 != 0) then errs := "the loader changes the image" :: errs
    else if cmd == 0x80000034 then errs := "chained fixups are not read" :: errs
    o := o + le b (o + 4) 4
  if !code || text.2.2 == 0 then return ⟨segs, syms, "", errs⟩
  let (raw, elf, list) := ((dir / "raw").toString, (dir / "raw.o").toString, (dir / "raw.args").toString)
  IO.FS.writeBinFile raw (b.extract text.2.1 (text.2.1 + text.2.2))
  let inside := syms.filter fun s => text.1 ≤ s.addr && s.addr < text.1 + text.2.2
  IO.FS.writeFile list (String.join (inside.toList.zipIdx.map fun (s, k) => s!"--add-symbol s{k}=.text:{s.addr - text.1},function\n"))
  discard <| run "objcopy" #["-I", "binary", "-O", "elf64-x86-64", "--rename-section", ".data=.text,alloc,load,readonly,code,contents",
    "--change-section-address", s!".data={text.1}", "@" ++ list, raw, elf]
  pure ⟨segs, syms, ← disassemble elf, errs⟩

def readPE (file : String) (code : Bool) : IO Linked := do
  let ls := ((← run "objdump" #["-h", file]).splitOn "\n").map words
  let mut segs := []
  let mut fixed := []
  let mut errs := []
  for (a, b) in ls.zip ls.tail do
    if let [_, name, size, va, _, off, _] := a then
      if let (some size, some va, some off) := (hex size, hex va, hex off) then
        if b.contains "READONLY," && b.contains "LOAD," then segs := (va, off, size) :: segs
        if b.contains "CODE" && name != ".text" then errs := s!"code in section {name}" :: errs
        if name == ".text" || name == ".rdata" then fixed := (va, size) :: fixed
  let mut base := 0
  for l in ((← run "objdump" #["-p", file]).splitOn "\n").map words do
    if let ["ImageBase", a] := l then base := (hex a).getD 0
    if let "reloc" :: _ :: "offset" :: _ :: at_ :: kind :: _ := l then
      let a := base + (hex (String.ofList (at_.toList.filter Char.isAlphanum))).getD 0
      if kind != "ABSOLUTE" && fixed.any (fun (va, n) => va ≤ a && a < va + n) then errs := s!"the loader changes the bytes at {a}" :: errs
    if l.take 2 == ["DLL", "Name:"] then errs := "imports" :: errs
  pure ⟨segs, (← nm #["-p", file]).map fun (n, ty, a) => ⟨n, a, ty.front.isUpper⟩, ← if code then disassemble file else pure "", errs⟩

/-- `mark`: the note on IBT and shadow stacks is expected; the crate leaves it out. -/
def readELF (file : String) (code mark : Bool) : IO Linked := do
  let dyn := HashSet.ofArray ((← nm #["-D", "--defined-only", file]).map (·.1))
  let mut errs := []
  if ((← run "readelf" #["-rW", file]).splitOn "R_X86_64").length > 1 then errs := "the loader changes the image" :: errs
  for l in ((← run "readelf" #["-lW", file]).splitOn "\n").map words do
    if l.head? == some "GNU_STACK" && l.dropLast.getLast? != some "RW" then errs := "executable stack" :: errs
  if (((← run "readelf" #["-nW", file]).splitOn "x86 feature: IBT, SHSTK").length == 2) != mark then
    errs := (if mark then "no mark for IBT and shadow stacks" else "a mark for IBT and shadow stacks") :: errs
  pure ⟨← elfSegments file, (← nm #["-p", file]).map fun (n, _, a) => ⟨n, a, dyn.contains n⟩, ← if code then disassemble file else pure "", errs⟩

/-- The symbols that start an atom, if the Mach-O object lets the linker move atoms: all but further entries, and but
those of the macros' own (`l_..`) at the start of a section. -/
def atomStarts (b : ByteArray) : List String := Id.run do
  if le b 24 4 &&& 0x2000 == 0 then return []
  let mut o := 32
  let mut out := []
  let mut begins := []
  for _ in [0:le b 16 4] do
    if le b o 4 == 0x19 then begins := (List.range (le b (o + 64) 4)).map fun s => le b (o + 72 + 80 * s + 32) 8
    if le b o 4 == 2 then
      for s in [0:le b (o + 12) 4] do
        let p := le b (o + 8) 4 + 16 * s
        let name := cstr b (le b (o + 16) 4 + le b p 4) 999
        if le b (p + 4) 1 &&& 0xee == 0xe && le b (p + 6) 2 &&& 0x200 == 0 &&
          !(name.startsWith "l_" && begins[le b (p + 5) 1 - 1]? == some (le b (p + 8) 8)) then out := name :: out
    o := o + le b (o + 4) 4
  return out

/-- Assembles and links the files; returns the library and the symbols that start atoms. -/
def build (c : Setup) (dir : System.FilePath) (tag : String) (paths : List String) : IO (String × List String × List String) := do
  let mut objs : Array String := #[]
  if c.rustc then
    let some inc := (c.flags.filter (·.startsWith "-I")).toList.head? | throw (IO.userError "-I for the directory of the macros")
    let inc ← IO.FS.realPath (System.FilePath.mk (inc.drop 2).toString / (if c.format == .macho then "fastp_macho.inc" else "fastp_elf.inc"))
    let head := "#![feature(no_core, rustc_attrs)]\n#![allow(internal_features)]\n#![no_core]\n" ++ String.join
      (["global_asm", "concat", "include_str"].map fun m => "#[rustc_builtin_macro] macro_rules! " ++ m ++ " { () => {} }\n")
    let body ← paths.mapM fun (p : String) => do
      pure s!"global_asm!(concat!(include_str!(\"{inc}\"), include_str!(\"{← IO.FS.realPath p}\")), options(att_syntax, raw));\n"
    let (rs, o) := ((dir / s!"{tag}.rs").toString, (dir / s!"{tag}.o").toString)
    IO.FS.writeFile rs (head ++ String.join body)
    discard <| run "env" #["RUSTC_BOOTSTRAP=1", c.cc, "-O", "--crate-type", "lib", "--emit", "obj", "--target", c.target, "-o", o, rs]
    objs := #[o]
  else
    for p in paths do
      let o := (dir / s!"{tag}{objs.size}.o").toString
      discard <| run c.cc ((if c.target == "" then #[] else #["-target", c.target]) ++ #["-c", "-x", "assembler-with-cpp"] ++ c.flags ++ #[p, "-o", o])
      objs := objs.push o
  let out := (dir / s!"{tag}.lib").toString
  let mut errs := []
  let mut loose := []
  match c.format, c.lld with
  | .elf, l =>
    let keep := (dir / "keep").toString
    IO.FS.writeFile keep ("{ global: " ++ String.join (c.only.map (· ++ "; ")) ++ "local: *; };\n")
    discard <| run (l.getD "ld") (#["-shared", "-z", "defs", "-z", "text", "-z", "separate-code", "-o", out] ++
      (if c.strip then #["--gc-sections"] else #[]) ++ (if c.only.isEmpty then #[] else #["--version-script", keep]) ++ objs)
  | .coff, l =>
    for o in objs do
      if ((← run "objdump" #["-h", o]).splitOn "LINK_ONCE").length > 1 then errs := "a COMDAT section" :: errs
    match l with
    | some l => discard <| run l (#["-flavor", "link", "/dll", "/noentry", "/debug:symtab", "/out:" ++ out] ++
        (if c.strip then #["/opt:ref,icf"] else #[]) ++ objs)
    | none => discard <| run "ld" (#["-m", "i386pep", "--dll", "-e", "0", "-o", out] ++ (if c.strip then #["--gc-sections"] else #[]) ++ objs)
  | .macho, l =>
    for o in objs do loose := loose ++ atomStarts (← IO.FS.readBinFile o)
    discard <| run (l.getD "ld64.lld") (#["-flavor", "darwin", "-arch", "x86_64", "-platform_version", "macos", "11.0", "11.0", "-dylib", "-o", out] ++
      (if c.strip then #["-dead_strip"] else #[]) ++ (c.only.toArray.flatMap fun n => #["-exported_symbol", "_" ++ n]) ++ objs)
  pure (out, loose, errs)

/-- A block of data that starts no atom belongs to the atom before it, which may be the last one of any earlier file
(the others may be left out).  `home` gives the file of each label. -/
def atoms (r : Parsed) (starts : List String) (home : HashMap String Nat) : List String := Id.run do
  let starts := HashSet.ofList (starts.map fun n => if n.startsWith "_" then (n.drop 1).toString else n)
  let code := r.prog.code.toArray
  let mut errs := starts.toArray.filterMap fun n => if home.contains n then none else some s!"the atom {n} is not in the text"
  for (n, i) in r.prog.labels do
    if starts.contains n && i > 0 && falls code[i - 1]! then errs := errs.push s!"code falls into the atom {n}"
  let mut atom := ("", 0, 0)      -- name, file, alignment that the text gives it (0: any)
  let mut least := ("", 0)        -- of the last atoms of the earlier files
  let mut last := none
  for (n, j, o) in r.dataLabels do
    let (d, f) := (r.prog.data[j]!, home.getD n 0)
    if atom.2.1 != f then
      if Nat.gcd least.2 atom.2.2 != least.2 then least := (atom.1, Nat.gcd least.2 atom.2.2)
      atom := (least.1, f, least.2)
    if starts.contains n then
      if 0 < o && o < d.size then errs := errs.push s!"the atom {n} begins inside a block"
      atom := (n, f, Nat.gcd d.align o)
    if last != some j && atom.2.2 % d.align != 0 then
      errs := errs.push s!"the alignment ({d.align}) of {n} rests on {atom.1} ({atom.2.2})"
    last := some j
  return errs.toList

def checkFormat (c : Setup) (paths : List String) : IO (Nat × Nat × List String) := do
  let r ← readFiles paths false
  let texts ← paths.mapM fun (p : String) => IO.FS.readFile p
  IO.FS.withTempDir fun dir => do
  let macho := c.format == .macho
  let mut want : Array (HashSet Nat) := .replicate paths.length {}
  let source := texts.toArray.map fun t => (t.splitOn "\n").toArray
  for (i, f, l) in r.prog.code.zip r.lines do
    let t := (source[f]!.getD (l - 1) "").toLower
    if i.mn != .s .ud || (t.splitOn "ud2").length > 1 || (t.splitOn "int3").length > 1 then want := want.modify f (·.insert l)
  let mut copies := []
  for (t, f) in texts.zipIdx do
    let p := (dir / s!"marked{f}.S").toString
    IO.FS.writeFile p (marked macho (macho && !c.rustc) f t want[f]!)
    copies := copies ++ [p]
  let read (f : String) (code : Bool) := match c.format with
    | .elf => readELF f code (!c.rustc) | .coff => readPE f code | .macho => readMachO dir f code
  let (lib, loose, e1) ← build c dir "plain" paths
  let plain ← read lib true
  let hints ← read (← build c dir "marked" copies).1 false
  let labels := texts.zipIdx.toArray.map fun (t, _) => labelsOf t
  let mut place : HashMap Nat (Nat × Nat) := {}
  let mut syms : HashMap String (List Nat) := {}
  for s in hints.syms do
    if let [x, f, l] := s.name.splitOn "." then
      if let (some f, some l) := (f.toNat?, l.toNat?) then
        if x == "xc" then place := place.insert s.addr (f, l)
        if x == "xl" then syms := syms.insert labels[f]![l]!.2.1 [s.addr]
  let mut dis : Array Dis := #[]
  let own := (plain.syms.find? (·.name == "__CTOR_LIST__")).map (·.addr)      -- GNU ld ends the code of a PE file with lists
  for l in plain.text.splitOn "\n" do
    if let a :: t :: rest := l.splitOn ":\t" then
      if let some a := (hex (Str.str (Str.trim a.toList))).filter (fun a => own.all (a < ·)) then
        let (f, n) := place.getD a (paths.length, 0)
        dis := dis.push ⟨a, Str.str (Str.trim (":\t".intercalate (t :: rest)).toList), f, n⟩
  -- the names by which C finds functions and tables, and what is exported
  let real : HashMap String Symbol := HashMap.ofList (plain.syms.toList.map fun s => (s.name, s))
  let hidden := c.flags.contains "-DFASTP_HIDE"
  let mut errs := e1 ++ plain.errs
  let mut public_ : HashSet String := {}
  for (k, n, _) in labels.flatten do
    let shared := k == "FASTP_FUNC" || k == "FASTP_LOCAL" || k == "FASTP_DATA"
    let name := if macho && shared then "_" ++ n else n
    -- COFF has no hidden names: there the question is which names other objects can see
    let out := if c.format == .coff then shared && !c.strip else k == "FASTP_FUNC" && !hidden && (c.only.isEmpty || c.only.contains n)
    if out then public_ := public_.insert name
    match real[name]? with
    | some s => if syms[n]? != some [s.addr] then errs := s!"{name} is not at the label {n}" :: errs
    | none => if out || shared && !c.strip then errs := s!"no symbol {name}" :: errs
  for s in plain.syms do
    if s.exported != public_.contains s.name && (c.format != .coff || syms.contains s.name && !c.strip) then errs := s!"{s.name} is {if s.exported then "" else "not "}exported" :: errs
  errs := errs ++ atoms r loose (HashMap.ofList (labels.zipIdx.flatMap fun (l, f) => l.map fun (_, n, _) => (n, f)).toList)
  let (n, nb, es) := compare paths r { dis, syms, segs := plain.segs, bytes := ← IO.FS.readBinFile lib, stripped := c.strip,
                                        tables := c.flags.contains "-DFASTP_TABLES_IN_TEXT" } false
  pure (n, nb, errs ++ es)

/-- `crosscheck --format=elf|coff|macho [--cc=COMPILER] [--target=TRIPLE] [--lld[=PATH]] [--rustc] [--strip] [--export=NAME..] [flags] FILES`:
clang with the usual triple of the format, and GNU ld but for Mach-O, unless told otherwise; LLVM's linker is the one of Lean's toolchain. -/
def mainFormats (args : List String) : IO UInt32 := do
  let opt (n : String) := args.filterMap fun a => if a.startsWith s!"--{n}=" then some (a.drop (n.length + 3)).toString else none
  let some f := (opt "format").head? | main args
  let some format := [("elf", Format.elf), ("coff", .coff), ("macho", .macho)].lookup f | throw (IO.userError "format")
  let rustc := args.contains "--rustc"
  let cc := (opt "cc").headD (if rustc then "rustc" else "clang")
  let usual := match format, rustc with
    | .elf, true => "x86_64-unknown-linux-gnu" | .elf, false => if cc == "gcc" then "" else "x86_64-linux-gnu"
    | .coff, _ => "x86_64-w64-mingw32" | .macho, true => "x86_64-apple-darwin" | .macho, false => "x86_64-apple-macos11"
  let lld ← match opt "lld" with
    | p :: _ => pure (some p)
    | [] => if format == .macho || args.contains "--lld" then do pure (some ((← Lean.findSysroot) / "bin" / "ld.lld").toString) else pure none
  let c : Setup := ⟨format, cc, (args.filter fun a => a.startsWith "-" && !a.startsWith "--").toArray, (opt "target").headD usual, lld,
    rustc, args.contains "--strip", opt "export"⟩
  let files := args.filter (!·.startsWith "-")
  try
    let (n, b, es) ← checkFormat c files
    IO.println s!"{files}: {n} instructions, {b} bytes of data compared, {es.length} differences"
    for e in es.take (((opt "show").head?.bind (·.toNat?)).getD 5) do IO.println ("  " ++ e)
    pure (if es.isEmpty then 0 else 1)
  catch e => IO.println s!"{files}: FAILED {(toString e).take 600}"; pure 1

end Isa.X86.CrossCheck
