import Isa.X86.Parse
import Isa.A64.Parse
/-!
# Whole files: labels, sections, data

* Instructions are numbered in the order of the text, over all files.
* Padding for alignment is skipped: the instruction "after" another is the next one of the text.
  Padding that execution could run into must consist of NOPs, and must not follow a call directly.
* Where execution could run off the end of a section, a trap (`ud`) is inserted.
* Data is cut into blocks where the section changes and where an alignment directive asks for more
  than the current block has (a smaller alignment pads the block); a data label is a block and an offset.
  Nothing is assumed of how blocks lie to one another.
* AArch64 text names x18 only after the comment `#@ x18`.  The code from `#@ public-code` to the end of the function is for public data
  (`Instr.forPublic`), and exempt from the rule on plain loads (`Instr.plainLoad`).
* The code's files keep to a short list of directives and characters (`strictDirective`, `strictLine`).
  With `lenient` (for exploring other files) more is let through, and unknown symbols become empty
  data blocks.  Certificates never use it.
-/
namespace Isa.Core
open X86
open Std (HashMap)

/-- What the parser returns besides the program. -/
structure Parsed where
  prog : Program
  dataLabels : List (String × Nat × Nat)   -- name, block, offset
  notes : List (Nat × String)              -- comments "# @...": number of the next instruction, text after "@"
  lines : List (Nat × Nat)                 -- for each instruction: file, line
  deriving Inhabited

inductive Target where
  | code (i : Nat)
  | data (j off : Nat)
  deriving Inhabited

structure Block where
  align : Nat
  bytes : Array Nat := #[]
  deriving Inhabited

structure RState where
  code : Array (RawInstr × Nat × Nat) := #[]      -- instruction, file, line
  blocks : Array Block := #[]
  notes : Array (Nat × String) := #[]
  locals : Array (HashMap String Target) := #[]   -- for each file
  order : Array (String × Target) := #[]
  globals : HashMap String Nat := {}              -- exported name ↦ file
  visible : HashMap String Unit := {}             -- names that other objects may replace
  att : Bool := true
  sect : String := ".text"
  isText : Bool := true
  stack : List (String × Bool) := []
  lastText : String := ""        -- section of the last instruction
  openBlock : Bool := false      -- the last block can be continued
  align : Nat := 1               -- alignment known at this place, if nothing was emitted since the directive
  pending : List String := []    -- labels in text since the last instruction
  numeric : HashMap String Nat := {}
  comment : Bool := false
  exemptCode : Bool := false     -- between "#@ public-code" and the end of the function
  padded : List String := []     -- labels that stand just before padding
  begun : Bool := false          -- the file has named its first section (FASTP_TEXT or FASTP_RODATA)
  a64 : Bool := false            -- the file is AArch64 text (it includes fastp_asm_a64.h)
  x18 : Bool := false            -- the file may name x18, which is otherwise left to the platform (#@ x18)
  vl : Nat := 0                  -- the SVE vector length that an AArch64 file states (#@ vl 128, 256 or any)

def RState.falls (st : RState) : Bool :=
  match st.code.back? with
  | some (i, _) => !(i.mn == .s .jmp || i.mn == .s .ret || i.mn == .s .ud || i.mn == .a .b || i.mn == .a .ret || i.mn == .a .udf || i.mn matches .a (.br false _)) ||
    !st.pending.isEmpty
  | none => !st.pending.isEmpty

def RState.afterCall (st : RState) : Bool :=
  match st.code.back? with
  | some (i, _) => i.mn == .s .call || i.mn == .a .bl || (i.mn matches .a (.br true _))
  | none => false

def RState.emit (st : RState) (i : RawInstr) (f l : Nat) : RState :=
  { st with code := st.code.push (i, f, l), pending := [], align := 1, openBlock := false, lastText := st.sect }

def RState.trap (st : RState) (f l : Nat) : RState :=
  if st.falls then st.emit { mn := .s .ud, ops := [] } f l else st

def RState.define (st : RState) (f : Nat) (name : String) (t : Target) : RState :=
  { st with locals := st.locals.modify f (·.insert name t), order := st.order.push (name, t) }

def RState.block (st : RState) : RState :=
  if st.openBlock then st else { st with blocks := st.blocks.push { align := st.align }, openBlock := true }

def RState.enter (st : RState) (sect : String) (isText : Bool) (f l : Nat) : RState :=
  let st := if isText && sect != st.lastText then { st.trap f l with lastText := sect } else st
  { st with sect, isText, openBlock := false, align := 1 }

def RState.label (st : RState) (f : Nat) (name : String) : P RState := do
  let (st, name) :=
    if name.all Char.isDigit then
      let k := st.numeric.getD name 0 + 1
      ({ st with numeric := st.numeric.insert name k }, s!"{name}:{k}")
    else (st, name)
  if st.locals[f]!.contains name then throw s!"label defined twice: {name}"
  if st.isText then
    pure { st.define f name (.code st.code.size) with pending := name :: st.pending }
  else
    let st := st.block
    pure (st.define f name (.data (st.blocks.size - 1) st.blocks.back!.bytes.size))

/-- Append data.  In a text section (`lenient` only) the labels just seen become data labels. -/
def RState.data (st : RState) (lenient : Bool) (f l : Nat) (bytes : List Nat) : P RState := do
  let mut st := st
  if st.isText then
    if !lenient then throw "data in a text section"
    let pend := st.pending
    let al := st.align
    let wasOpen := st.openBlock
    st := { st with pending := [] }
    st := st.trap f l
    st := { st with align := al, openBlock := wasOpen }.block
    for n in pend do
      let t := Target.data (st.blocks.size - 1) st.blocks.back!.bytes.size
      st := { st with locals := st.locals.modify f (·.insert n t),
                      order := (st.order.filter (·.1 != n)).push (n, t) }
  else st := st.block
  pure { st with align := 1, blocks := st.blocks.modify (st.blocks.size - 1) fun b => { b with bytes := b.bytes ++ bytes } }

def leBytes (v : Int) (n : Nat) : List Nat :=
  (List.range n).map fun i => ((v % 2 ^ (8 * n)).toNat >>> (8 * i)) % 256

/-- Padding in text, of NOPs or of other bytes; `maybeEmpty` if its length is not known here.  A label just before
padding names another address than the instruction after it, which this parser gives it: such a label may be the
target of jumps and calls, which run into the padding, but not an address that code computes with (`parseFiles`). -/
def RState.pad (st : RState) (lenient nops maybeEmpty : Bool) (f l : Nat) : P RState :=
  let st := { st with padded := st.pending ++ st.padded }
  if !st.falls then pure st
  else if !nops then
    if maybeEmpty && !lenient then throw "execution can run into padding that is not NOPs" else pure (st.trap f l)
  else if st.afterCall then
    if !maybeEmpty then pure (st.emit { mn := .s .nop, ops := [] } f l)
    else if lenient then pure st else throw "alignment directly after a call: put a nop between them"
  else pure st

def sectionIsText (args : List Str) : P Bool :=
  match args with
  | n :: r =>
    let n := n.str
    let exec := match r with | fl :: _ => fl.contains 'x' | [] => false
    let write := match r with | fl :: _ => fl.contains 'w' | [] => false
    if exec || n == ".text" || n.startsWith ".text." then pure true
    else if write || n.startsWith ".data" || n.startsWith ".bss" then throw "writable data"
    else pure false
  | [] => throw "section"

/-- Names of the code's files: a lower-case letter first (after `L` or `.L`, as local labels begin), then letters, digits
and `_`, at least one `_` among them.  No name that a C preprocessor defines for some target has this shape
(`linux`, `unix`, `sun`, `i386`, `WIN64`, `TARGET_OS_MAC` have no `_` or begin with a capital), nor has a register. -/
def plainName (n : String) : Bool :=
  let n := if n.startsWith ".L" then String.ofList (n.toList.drop 1) else n
  let body := if n.startsWith "L" then String.ofList (n.toList.drop 1) else n
  body.front.isLower && n.all (fun c => c.isAlphanum || c == '_') && n.toList.contains '_' && !regTable.contains n.toLower

/-- An argument of a `.cfi_` directive: a register or a number (AArch64: x0 to x30, sp, fp, lr). -/
def cfiArg (a64 : Bool) (a : Str) : Bool :=
  (match a with | '%' :: r => !a64 && regTable.contains (Str.str r).toLower | _ => false) || (parseInt a).toBool ||
    (a64 && (["sp", "fp", "lr"].contains (Str.str a) ||
      (a.head? == some 'x' && (parseNat a.tail).any (· ≤ 30) && (a.length == 2 || a.tail.head? != some '0'))))

/-- The directives of the code's files. -/
def strictDirective (st : RState) (d : String) (args : List Str) : Bool :=
  if d.startsWith "FASTP_" then args.all (fun a => plainName a.str && (st.a64 || !a.str.startsWith "L")) && args.length ≤ 1
  else if d == ".p2align" then (args.head?.any fun a => (parseNat a).any (· ≤ 12)) &&
    (st.isText || args.tail.map parseNat == [some 0])
  else if d.startsWith ".cfi_" then
    [".cfi_def_cfa", ".cfi_def_cfa_offset", ".cfi_def_cfa_register", ".cfi_adjust_cfa_offset", ".cfi_offset",
     ".cfi_restore", ".cfi_escape", ".cfi_remember_state", ".cfi_restore_state"].contains d && args.all (cfiArg st.a64 ·)
  else ([".skip", ".zero"].contains d && args.length ≤ 2 && args.all (fun a => (parseInt a).toBool) &&
      (args.head?.any fun a => match parseInt a with | .ok v => 0 ≤ v && v ≤ 4096 | .error _ => false)) ||
    (!st.isText && [".quad", ".long", ".short", ".byte"].contains d) ||
    (st.a64 && d == ".arch_extension" && args.length == 1 &&
      ["sha3", "sve", "sve2", "sve2-bitperm", "aes", "sha2", "crypto"].contains (args.headD []).str)

def afterClose : Str → Str
  | '*' :: '/' :: r => r
  | _ :: r => afterClose r
  | [] => []

/-- What a line of a file of the code may hold, so that a C preprocessor and both assemblers see the
statement that this parser sees: `code` is the line without its comments. -/
def strictLine (first inComment : Bool) (line code : Str) (a64 : Bool := false) : P Unit := do
  if line.any fun c => c == '\\' || (c.toNat < 32 && c != '\t') || 127 ≤ c.toNat then throw "control character, backslash or a character beyond ASCII"
  -- trigraphs (`??/` is a backslash where a preprocessor reads them)
  if (line.zip line.tail).any (· == ('?', '?')) then throw "trigraph"
  if code.any fun c => !(c.isAlphanum || " \t_.,:$%(){}+-*".contains c || (a64 && "[]!#/".contains c)) then throw "character"
  if first then
    if line == "#include \"fastp_asm.h\"".toList || line == "#include \"fastp_asm_a64.h\"".toList then return
    else throw "the first line includes fastp_asm.h or fastp_asm_a64.h"
  let t := Str.trim line
  if inComment || t.take 2 == ['/', '*'] then
    -- a block comment has its lines to itself
    if !(Str.trim (afterClose (if inComment then t else t.drop 2))).isEmpty then throw "text after a block comment"
  else
    -- in AArch64 text a comment after the statement begins with //
    -- (and a slash of a predicate, p0/m or p0/z)
    let t := if a64 then (match (String.ofList t).splitOn "//" with | a :: _ => ((a.replace "/m" "").replace "/z" "").toList | [] => t) else t
    if t.any fun c => c == '/' || c == '"' || c == '\'' then throw "character"
    -- names of macros that the preprocessor knows
    if ((' ' :: t).zip (t.zip t.tail)).any fun (a, b, c) => b == '_' && (c == '_' || (c.isUpper && !a.isAlphanum)) then
      throw "reserved name"
    -- names that the macros test; encodings that ask for other extensions
    let parts (x : String) := ((String.ofList t).toLower.splitOn x).tail.map (·.trimAscii.toString)
    if !(parts "fastp_").all (fun _ => t.take 6 == "FASTP_".toList) || (parts "fastp_").length > 1 then throw "name of a switch"
    if !(parts "{vex}").all (fun x => x.startsWith "vpmadd52") || !(parts "{vex2}").isEmpty || !(parts "{evex}").all (fun x => x.startsWith "v") ||
      (parts "{vex3}").any (fun x => ["vpmadd52", "vpdp"].any fun m => (x.splitOn m).length > 1) then throw "encoding prefix"
    if t.head? == some '#' && t.take 2 != ['#', '@'] then throw "line for the preprocessor"

def ignoredDirectives : List String := [".type", ".size", ".hidden", ".file", ".ident"]

def RState.directive (st : RState) (lenient : Bool) (f l : Nat) (d : String) (rest : Str) : P RState := do
  let args := if rest.isEmpty then [] else (rest.splitTop ',').map Str.trim
  let name := rest.str
  let items (n : Nat) : P RState := do
    let vs ← args.mapM fun a => do
      match parseInt a with
      | .ok v => if -2 ^ (8 * n - 1) ≤ v && v < 2 ^ (8 * n) then pure v else throw "datum too large"
      | .error e => if lenient then pure 0 else throw e
    st.data lenient f l (vs.flatMap (leBytes · n))
  let fill (k : Nat) (dflt : Int) : P Int := match args[k]? with | some a => parseInt a | none => pure dflt
  let align (n : Nat) : P RState := do
    if args.length > 2 then throw "alignment with a limit"
    if !st.isText && st.openBlock && st.blocks.back!.align % n == 0 then
      let size := st.blocks.back!.bytes.size
      return ← st.data lenient f l (List.replicate ((n - size % n) % n) ((← fill 1 0) % 256).toNat)
    let st ← if st.isText then do st.pad lenient ((← fill 1 0x90) == 0x90 && !(st.a64 && 2 ≤ args.length)) true f l else pure st
    pure { st with align := max st.align n, openBlock := false }
  let skip (n : Nat) (byte : Int) : P RState :=
    let nops := byte == 0x90 && !st.a64
    if n == 0 then pure st
    else if st.isText && (st.pending.isEmpty || nops) then
      (st.pad lenient nops false f l).map fun s => { s with align := 1, openBlock := false }
    else st.data lenient f l (List.replicate n (byte % 256).toNat)
  if !lenient && !strictDirective st d args then throw s!"directive {d}"
  if st.a64 && (d == ".nops" || !d.startsWith ".cfi_" && st.isText && args.any (parseNat · == some 0x90)) then throw "the byte 0x90 is no NOP on AArch64"
  if d.startsWith ".cfi_" || ignoredDirectives.contains d then return st
  if d == ".arch_extension" then
    if st.a64 then return st else throw ".arch_extension in x86 text"
  match d with
  | ".globl" | ".global" => pure { st with globals := st.globals.insert name f }
  | ".text" => pure (st.enter ".text" true f l)
  | "FASTP_TEXT" => pure ({ (st.trap f l).enter (".text." ++ name) true f l with begun := true })
  | "FASTP_RODATA" => pure ({ st.enter (".rodata." ++ name) false f l with begun := true })
  | ".section" => do pure (st.enter args.head!.str (← sectionIsText args) f l)
  | ".pushsection" => do
    let t ← sectionIsText args
    pure ({ st with stack := (st.sect, st.isText) :: st.stack }.enter args.head!.str t f l)
  | ".popsection" =>
    match st.stack with
    | (s, t) :: r => pure ({ st with stack := r }.enter s t f l)
    | [] => throw ".popsection"
  | "FASTP_FUNC" | "FASTP_LOCAL" => do
    if !st.isText then throw "function in data"
    -- falling into a function is a trap: Mach-O's linker may drop or move what a symbol begins
    let st := st.trap f l
    let st := if d == "FASTP_FUNC" then { st with visible := st.visible.insert name () } else st
    let st ← RState.label { st with globals := st.globals.insert name f } f name
    pure (st.emit { mn := if st.a64 then .a .nop else .s .nop, ops := [] } f l)
  | "FASTP_STATIC" => do
    if !st.isText then throw "function in data"
    if !st.a64 then return ← st.label f name
    -- AArch64: a landing pad and NOPs follow the name
    let st ← (← st.pad lenient true true f l).label f name
    pure { st with padded := name :: st.padded }
  | "FASTP_END" => pure { st with exemptCode := false }
  | "FASTP_DATA" =>
    if st.isText then throw "data label in text" else RState.label { st with globals := st.globals.insert name f } f name
  | ".intel_syntax" => if name == "noprefix" then pure { st with att := false } else throw ".intel_syntax"
  | ".att_syntax" => pure { st with att := true }
  | ".p2align" => do align (2 ^ (← fill 0 0).toNat)
  | ".balign" => do align (← fill 0 1).toNat
  | ".quad" => items 8
  | ".long" | ".int" => items 4
  | ".short" | ".word" | ".value" => items 2
  | ".byte" =>
    if st.isText && lenient && st.falls && st.pending.isEmpty then
      -- NOPs written as bytes, and a jump to the next instruction
      match ← args.mapM parseInt with
      | 0x0f :: 0x1f :: _ | 0x66 :: 0x0f :: 0x1f :: _ | [0x66, 0x90] | [0x90] | [0xeb, 0] =>
        pure (st.emit { mn := .s .nop, ops := [] } f l)
      | _ => items 1
    else items 1
  | ".zero" | ".skip" | ".space" =>
    match fill 0 0 with
    | .ok n => do skip n.toNat (← fill 1 0)
    | .error e => if st.isText then do st.pad lenient ((← fill 1 0) == 0x90) true f l else throw e
  | ".nops" => do skip (← fill 0 0).toNat 0x90
  | ".fill" => do
    let (r, n, v) := ((← fill 0 0).toNat, (← fill 1 1).toNat, ← fill 2 0)
    if n == 1 then skip r v
    else if n ≤ 4 || (n ≤ 8 && 0 ≤ v && v < 2 ^ 32) then st.data lenient f l ((List.replicate r (leBytes v n)).flatten)
    else throw ".fill"
  | ".org" => if st.isText then do st.pad lenient ((← fill 1 0) == 0x90) true f l else throw ".org in data"
  | ".ifndef" | ".endif" => if lenient then pure st else throw d
  | _ => throw s!"unknown directive {d}"

/-- Remove comments; `inside` says whether a block comment is open. -/
def stripComments : Bool → Str → Str × Bool
  | true, '*' :: '/' :: r => stripComments false r
  | true, _ :: r => stripComments true r
  | false, '/' :: '*' :: r => stripComments true r
  | false, '/' :: '/' :: _ => ([], false)
  | false, '#' :: _ => ([], false)
  | false, c :: r => let (s, b) := stripComments false r; (c :: s, b)
  | b, [] => ([], b)

/-- The same for AArch64 text: `#` begins a comment only at the start of a line (immediates may be written with it). -/
def stripCommentsA64 (inside : Bool) (s : Str) : Str × Bool :=
  if !inside && (Str.trim s).head? == some '#' then ([], false) else
  let rec go : Bool → Str → Str × Bool
    | true, '*' :: '/' :: r => go false r
    | true, _ :: r => go true r
    | false, '/' :: '*' :: r => go true r
    | false, '/' :: '/' :: _ => ([], false)
    | false, c :: r => let (t, b) := go false r; (c :: t, b)
    | b, [] => ([], b)
  go inside s

/-- References `1f` and `1b` to numeric labels. -/
def RState.numericRef (st : RState) (o : RawOp) : RawOp :=
  match o.name with
  | some n =>
    let cs := n.toList
    if cs.length ≥ 2 && cs.dropLast.all Char.isDigit then
      let k := st.numeric.getD (Str.str cs.dropLast) 0
      if n.back == 'f' then { o with name := some s!"{Str.str cs.dropLast}:{k + 1}" }
      else if n.back == 'b' then { o with name := some s!"{Str.str cs.dropLast}:{k}" } else o
    else o
  | none => o

def RState.statement (st : RState) (lenient : Bool) (f l : Nat) (s : Str) : P RState := do
  let mut st := st
  let mut s := s.trim
  -- a file begins with its section: rustc joins all texts, so a file starts where the one before it ended
  if !lenient && !st.begun && !s.isEmpty && !(s.take 10 == "FASTP_TEXT".toList || s.take 12 == "FASTP_RODATA".toList ||
      st.a64 && s.take 16 == ".arch_extension ".toList) then      -- which puts nothing into a section
    throw "a statement before the first FASTP_TEXT or FASTP_RODATA"
  for _ in [0:4] do
    let w := s.takeWhile isSymChar
    if !w.isEmpty && (s.drop w.length).head? == some ':' then
      if !lenient && !plainName (Str.str w) then throw "name"
      -- a label that the text writes begins with L (not .L, which Mach-O keeps as a symbol); see strictDirective for macros
      if !lenient && !st.a64 && !(Str.str w).startsWith "L" then throw "a plain label begins with L"
      st ← st.label f (Str.str w)
      s := Str.trim (s.drop (w.length + 1))
  if s.isEmpty then return st
  let w := Str.str (s.takeWhile (!·.isWhitespace))
  if (w.startsWith "." && !(st.a64 && w == ".inst")) || (w.startsWith "FASTP_" && !(st.a64 && (w == "FASTP_ADR" || w == "FASTP_CALL"))) then
    st.directive lenient f l w (Str.trim (s.drop w.length))
  else
    if !st.isText then throw "instruction in data"
    let here := w == "FASTP_CALL"      -- bl to an exported function under a name that no other object replaces
    let i ← if st.a64 then A64.parseRaw (if here then "bl".toList ++ s.drop w.length else s) st.vl else parseRaw st.att s
    if st.a64 && !st.x18 && (s.splitOnP (!·.isAlphanum)).any (fun t => t == ['x', '1', '8'] || t == ['w', '1', '8']) then throw "x18"
    if !lenient then
      if (s.contains ':' && i.mn != .s .nop) || !i.ops.all (·.name.all fun n => plainName n || i.mn == .s .repStosq) then throw "name"
      if (i.mn == .s .jmp || i.mn == .s .call) && i.ops.any (·.name.isNone) || i.mn matches .a (.br ..) then throw "indirect jump"
    pure (st.emit { i with
      ops := i.ops.map fun o => if here then { o with name := o.name.map ("here." ++ ·) } else st.numericRef o, forPublic := st.exemptCode } f l)

def undouble : Str → Str
  | '{' :: '{' :: r => '{' :: undouble r
  | '}' :: '}' :: r => '}' :: undouble r
  | c :: r => c :: undouble r
  | [] => []

def RState.file (st : RState) (lenient att : Bool) (f : Nat) (text : String) : P RState := do
  let mut st := { st with locals := st.locals.push {}, att, stack := [], numeric := {}, comment := false,
                          lastText := "", begun := false, a64 := text.startsWith "#include \"fastp_asm_a64.h\"", vl := 0, x18 := false }.enter ".text" true f 0
  let mut l := 0
  for line in text.splitOn "\n" do
    l := l + 1
    let cs := line.toList
    match Str.trim cs with
    | '#' :: r =>
      if !st.comment then
        if let '@' :: n := Str.trim r then
          st := { st with notes := st.notes.push (st.code.size, Str.str n) }
          if let ["vl", k] := ((Str.str n).splitOn " ").filter (· != "") then
            if st.a64 && ["128", "256", "any"].contains k then st := { st with vl := k.toNat?.getD A64.anyVl } else throw s!"file {f}, line {l}: #@ vl"
    | _ => pure ()
    let (s, c) := if st.a64 then stripCommentsA64 st.comment cs else stripComments st.comment cs
    if !lenient then
      if let .error e := strictLine (l == 1) st.comment cs s st.a64 then throw s!"file {f}, line {l}: {e}: {line}"
    if !st.comment && Str.trim cs == "#@ public-code".toList then st := { st with exemptCode := true }
    if !st.comment && Str.trim cs == "#@ x18".toList then st := { st with x18 := true }
    st := { st with comment := c }
    for part in Str.splitTop (if lenient then undouble s else s) ';' do
      match st.statement lenient f l part with
      | .ok st' => st := st'
      | .error e => throw s!"file {f}, line {l}: {e}: {line}"
  if st.comment then throw s!"file {f}: a comment is not closed"
  pure (st.trap f l)

def Block.toData (b : Block) : Data :=
  { align := b.align, size := b.bytes.size,
    words := (List.range ((b.bytes.size + 7) / 8)).map fun k =>
      BitVec.ofNat 64 ((List.range 8).foldr (fun j a => b.bytes.getD (8 * k + j) 0 + 256 * a) 0) }

/-- Read files (syntax at their start: AT&T or Intel; text) as one program.  With `a64` every file has to be AArch64
text (it includes fastp_asm_a64.h), without it none may be. -/
def parseFiles (files : List (Bool × String)) (lenient : Bool := false) (a64 : Bool := false) : P Parsed := do
  if !lenient && files.any (!·.1) then throw "published files are in AT&T syntax"
  let mut st : RState := {}
  for (att, text) in files do
    st ← st.file lenient att st.locals.size text
    if st.a64 != a64 then throw s!"file {st.locals.size - 1}: {if a64 then "not" else "is"} AArch64 text"
  if !lenient then
    let mut names : HashMap String Unit := {}
    for (n, _) in st.order do
      if names.contains n then throw s!"{n} is defined in two files"
      names := names.insert n ()
  let mut blocks := st.blocks
  let mut externs : HashMap String Nat := {}
  let mut code : Array Instr := #[]
  for (i, f, l) in st.code do
    let find (n : String) : Option Target :=
      st.locals[f]![n]? <|> (st.globals[n]?.bind fun g => st.locals[g]![n]?)
    if lenient then
      for o in i.ops do
        if let some n := o.name then
          if n != "." && (find n).isNone && !externs.contains n then
            externs := externs.insert n blocks.size
            blocks := blocks.push { align := 1 }
    if !lenient then
      for o in i.ops do
        if let (.mem _, some n) := (o.op, o.name) then
          if st.padded.contains n then throw s!"file {f}, line {l}: the address of the label {n}, which stands before padding"
    let r := i.resolve fun n =>
      if n == "." then pure (.code code.size, 0) else
      let here := n.startsWith "here."
      let n := if here then (n.drop 5).toString else n
      if here && !st.visible.contains n then throw s!"FASTP_CALL of {n}, which is not exported" else
      if !lenient && !here && st.visible.contains n then throw s!"reference to the exported name {n}" else
      match find n with
      | some (.code k) => pure (.code k, 0)
      | some (.data j o) => pure (.data j, o)
      | none => match externs[n]? with
        | some j => pure (.data j, 0)
        | none => throw s!"unknown symbol {n}"
    match r with
    | .ok i => code := code.push i
    | .error e => throw s!"file {f}, line {l}: {e}"
  let order := st.order.toList
  pure {
    prog := { code := code.toList, data := blocks.toList.map Block.toData,
              labels := order.filterMap fun | (n, .code k) => some (n, k) | _ => none }
    dataLabels := order.filterMap (fun | (n, .data j o) => some (n, j, o) | _ => none) ++
      externs.toList.map fun (n, j) => (n, j, 0)
    notes := st.notes.toList
    lines := st.code.toList.map (·.2) }

/-- The program of the code's files (AT&T syntax); the empty program if the text is refused. -/
def Program.ofText (texts : List String) : Program :=
  match parseFiles (texts.map (true, ·)) with
  | .ok r => r.prog
  | .error _ => { code := [], data := [], labels := [] }

/-- The program of the code's AArch64 files; the empty program if the text is refused. -/
def Program.ofA64Text (texts : List String) : Program :=
  match parseFiles (texts.map (true, ·)) (a64 := true) with
  | .ok r => r.prog
  | .error _ => { code := [], data := [], labels := [] }

/-- A guess at the syntax of a file, for tools. -/
def looksAtt (text : String) : Bool := text.startsWith "#include" || (text.splitOn "%r").length > 1 || (text.splitOn "%xmm").length > 1 ||
  (text.splitOn "%ymm").length > 1 || (text.splitOn "%zmm").length > 1

def readFiles (paths : List String) (lenient : Bool := false) (a64 : Bool := false) : IO Parsed := do
  let fs ← paths.mapM fun (p : String) => do let t ← IO.FS.readFile p; pure (!lenient || looksAtt t, t)
  match parseFiles fs lenient a64 with
  | .ok r => pure r
  | .error e => throw (IO.userError e)

end Isa.Core
