import Std.Data.HashMap
import Isa.Lex
import Isa.Names
/-!
# From assembler text to `Program`

The parser of a subset of GNU assembler text, AT&T or Intel ("noprefix") syntax.  It is trusted
to read the text as the assembler does; `test/README.md` says how that is tested.  Whatever it
does not know it refuses.
-/
namespace Isa.X86
open Core
open Std (HashMap)

/-! ## Registers and mnemonics -/

def gprNames : List (String × Nat × Nat) :=
  let old := ["ax", "cx", "dx", "bx", "sp", "bp", "si", "di"]
  let low := ["al", "cl", "dl", "bl", "spl", "bpl", "sil", "dil"]
  (List.range 8).flatMap fun i =>
    [("r" ++ old[i]!, i, 64), ("e" ++ old[i]!, i, 32), (old[i]!, i, 16), (low[i]!, i, 8),
     (s!"r{i+8}", i + 8, 64), (s!"r{i+8}d", i + 8, 32), (s!"r{i+8}w", i + 8, 16), (s!"r{i+8}b", i + 8, 8)]

def regTable : HashMap String Operand :=
  HashMap.ofList <|
    gprNames.map (fun (s, n, w) => (s, Operand.r n w)) ++
    [("ah", .r 16 8), ("ch", .r 17 8), ("dh", .r 18 8), ("bh", .r 19 8)] ++
    (List.range 32).flatMap (fun i =>
      [(s!"xmm{i}", Operand.v i 128), (s!"ymm{i}", .v i 256), (s!"zmm{i}", .v i 512)]) ++
    (List.range 8).map (fun i => (s!"k{i}", Operand.k i))

def ccNames : List (String × CC) :=
  [("o", .o), ("no", .no), ("b", .b), ("c", .b), ("nae", .b), ("ae", .ae), ("nb", .ae), ("nc", .ae),
   ("e", .e), ("z", .e), ("ne", .ne), ("nz", .ne), ("be", .be), ("na", .be), ("a", .a), ("nbe", .a),
   ("s", .s), ("ns", .ns), ("l", .l), ("nge", .l), ("ge", .ge), ("nl", .ge), ("le", .le), ("ng", .le),
   ("g", .g), ("nle", .g)]

def scalarTable : HashMap String SMn :=
  HashMap.ofList <|
    (ctor_table% SMn).filter (fun p => p.1 != "ud" && p.1 != "repStosq") ++
    ccNames.flatMap (fun (s, c) => [("j" ++ s, SMn.jcc c), ("cmov" ++ s, .cmov c), ("set" ++ s, .set c)]) ++
    [("sal", .shl), ("movabs", .mov), ("movsxd", .movsx), ("cqto", .cqo), ("cltd", .cdq),
     ("endbr64", .nop), ("lfence", .lfence), ("fwait", .fwait), ("wait", .fwait), ("ud2", .ud), ("int3", .ud)]

def vectorTable : HashMap String VMn := HashMap.ofList (ctor_table% VMn)

def suffixBytes : Char → Option Nat
  | 'b' => some 1 | 'w' => some 2 | 'l' => some 4 | 'q' => some 8 | _ => none

/-! ## Operands -/

def fits32 (v : Int) : Bool := -2 ^ 31 ≤ v && v < 2 ^ 31

def addrReg (s : Str) : P Nat :=
  match regTable[s.trim.lower.str]? with
  | some (.r n 64) => pure n
  | _ => throw s!"address register expected: {s.str}"

def mkMem (base : Option Nat) (index : Option (Nat × Nat)) (rip : Bool) (sy : Option String) (d : Int)
    (size : Nat) : P RawOp := do
  if !fits32 d then throw "displacement too large"
  if rip != sy.isSome then throw "symbols are addressed relative to rip only, and rip with a symbol only"
  if rip && (base.isSome || index.isSome) then throw "rip with other registers"
  if let some (r, s) := index then
    if r == 4 || !(s == 1 || s == 2 || s == 4 || s == 8) then throw "bad index"
  if base.isNone && index.isNone && !rip then throw "absolute address"
  pure { op := .mem { base, index, disp := BitVec.ofInt 64 d, size }, name := sy }

def parseImm (s : Str) : P RawOp := do
  let v ← parseInt s
  if v < -2 ^ 63 || 2 ^ 64 ≤ v then throw "immediate too large"
  pure { op := .imm (BitVec.ofInt 64 v) }

def parseLabel (s : Str) : P RawOp :=
  if !s.isEmpty && s.all isSymChar then pure { op := .label (.code 0), name := some s.str }
  else throw s!"operand not understood: {s.str}"

def pct : Str → P Str
  | '%' :: r => pure r
  | s => throw s!"register expected: {s.str}"

def attOperand (jump : Bool) (s : Str) : P RawOp :=
  match s with
  | '%' :: r => if jump then throw "indirect jump without *" else
    match regTable[Str.str (Str.lower r)]? with
    | some o => pure { op := o }
    | none => throw s!"unknown register {s.str}"
  | '*' :: '%' :: r => if jump then do pure { op := .r (← addrReg r) 64 } else throw "*"
  | '$' :: r => parseImm r
  | _ =>
    if jump then parseLabel s else do
    let d := s.takeWhile (· != '(')
    let inner := (s.dropWhile (· != '(')).drop 1
    if inner.getLast? != some ')' then throw s!"operand not understood: {s.str}"
    let (sy, v) ← if (Str.trim d).isEmpty then pure (none, 0) else parseSymExpr d
    let parts := (Str.splitTop inner.dropLast ',').map Str.trim
    let base (b : Str) : P (Option Nat) := if b.isEmpty then pure none else do pure (some (← addrReg (← pct b)))
    match parts with
    | [b] => if b.lower == "%rip".toList then mkMem none none true sy v 0
             else mkMem (← base b) none false sy v 0
    | [b, i] => mkMem (← base b) (some (← addrReg (← pct i), 1)) false sy v 0
    | [b, i, sc] => mkMem (← base b) (some (← addrReg (← pct i), (← parseInt sc).toNat)) false sy v 0
    | _ => throw s!"operand not understood: {s.str}"

def ptrSizes : List (String × Nat) :=
  [("byte", 1), ("word", 2), ("dword", 4), ("qword", 8), ("xmmword", 16), ("ymmword", 32), ("zmmword", 64)]

def intelOperand (jump : Bool) (s : Str) : P RawOp := do
  if let some o := regTable[s.lower.str]? then return { op := o }
  if s.getLast? == some ']' then
    if jump then throw "indirect jump through memory"
    let pre := Str.lower (Str.trim (s.takeWhile (· != '[')))
    let size ← if pre.isEmpty then pure 0 else
      match ptrSizes.lookup (Str.str (pre.takeWhile Char.isAlpha)) with
      | some n => if Str.trim (pre.dropWhile Char.isAlpha) == "ptr".toList then pure n else throw s!"size: {s.str}"
      | none => throw s!"size: {s.str}"
    let inner := ((s.dropWhile (· != '[')).drop 1).dropLast
    let mut base : Option Nat := none
    let mut index : Option (Nat × Nat) := none
    let mut rip := false
    let mut sy : Option String := none
    let mut d : Int := 0
    for (neg, t) in sumTerms inner do
      let fs := (Str.splitTop t '*').map Str.trim
      let isReg (x : Str) := regTable.contains x.lower.str
      if t.lower == "rip".toList && !neg && !rip then rip := true
      else if fs.any isReg then
        if neg then throw "negative register"
        match fs with
        | [r] =>
          if base.isNone then base := some (← addrReg r)
          else if index.isNone then index := some (← addrReg r, 1) else throw "three registers"
        | [a, b] =>
          if index.isSome then throw "two indices"
          let (r, sc) := if isReg a then (a, b) else (b, a)
          index := some (← addrReg r, (← parseInt sc).toNat)
        | _ => throw s!"address: {s.str}"
      else match parseProduct t with
        | some n => d := if neg then d - n else d + n
        | none =>
          if sy.isNone && !neg && !t.isEmpty && t.all isSymChar then sy := some t.str
          else throw s!"address: {s.str}"
    if let (some b, some (4, 1)) := (base, index) then
      base := some 4; index := some (b, 1)
    return ← mkMem base index rip sy d size
  if jump then parseLabel s else parseImm s

/-- Decorations in braces after an operand: mask, zeroing, broadcast. -/
def decorations (s : Str) : P (Str × Nat × Bool × Bool) := do
  let body := s.takeWhile (· != '{')
  let mut mask := 0
  let mut zero := false
  let mut bc := false
  let rest := (s.dropWhile (· != '{')).filter (fun c => !c.isWhitespace && c != '{' && c != '%')
  for d in (rest.splitOn '}').filter (!·.isEmpty) do
    match d with
    | ['k', c] => if '1' ≤ c && c ≤ '7' then mask := c.toNat - 48 else throw "mask"
    | ['z'] => zero := true
    | '1' :: 't' :: 'o' :: _ => bc := true
    | _ => throw s!"decoration {Str.str d}"
  pure (Str.trim body, mask, zero, bc)

def _root_.Isa.Core.RawOp.setSize (n : Nat) (o : RawOp) : RawOp :=
  match o.op with
  | .mem m => { o with op := .mem { m with size := n } }
  | _ => o

def _root_.Isa.Core.RawOp.bytes? (o : RawOp) : Option Nat :=
  match o.op with
  | .r _ w => some (w / 8)
  | .mem m => if m.size == 0 then none else some m.size
  | _ => none

/-- Sizes of memory operands and ranges of immediates of a scalar instruction; `sfx` is the size
that an AT&T suffix names. -/
def finishScalar (m : SMn) (sfx : Option Nat) (ops : List RawOp) : P RawInstr := do
  match m with
  | .nop | .ud => if ops.length ≤ 1 && ops.all (·.name.isNone) then return { mn := .s m, ops := [] } else throw "operands"
  | .lfence | .fwait => if ops.isEmpty then return { mn := .s m, ops := [] } else throw "operands"
  | .lea => return { mn := .s m, ops := ops.map (·.setSize 0) }
  | .jmp | .call | .jcc _ | .ret | .leave =>
    if sfx.isSome && sfx != some 8 then throw "size of a control instruction"
    return { mn := .s m, ops }
  | .movzx | .movsx => return { mn := .s m, ops }
  | _ => pure ()
  let first := ops.head?.bind (·.bytes?)
  let anyReg := (ops.filter fun o => match o.op with | .r .. => true | _ => false).head?.bind (·.bytes?)
  let countReg := match m with
    | .shl | .shr | .sar | .rol | .ror | .rcl | .rcr => true
    | _ => false
  let size? : Option Nat := match m with
    | .set _ => some 1
    | .push | .pop => some 8
    | _ => first <|> sfx <|> (if countReg then none else anyReg)
  let some size := size? | if ops.isEmpty then return { mn := .s m, ops } else throw "operand size unknown"
  -- a count in a register is %cl (LLVM reads `shrq %rcx, %rax` as a shift by 1 into another register)
  if countReg && ops.length == 2 && (match ops[1]!.op with | .r n w => n != 1 || w != 8 | _ => false) then throw "count register"
  if sfx.isSome && sfx != some size then throw "suffix and operand size differ"
  let byteImm := match m with
    | .shl | .shr | .sar | .rol | .ror | .rcl | .rcr | .shld | .shrd | .rorx | .bt | .bts | .btr | .btc => true
    | _ => false
  let toReg := match ops.head?.map (·.op) with | some (.r ..) => true | _ => false
  let ops ← ops.mapM fun o =>
    match o.op with
    | .mem x => if x.size == 0 || x.size == size then pure (o.setSize size) else throw "operand sizes differ"
    | .imm v =>
      if byteImm then
        if -128 ≤ v.toInt && v.toInt < 256 then pure { op := .imm (W.ext v 0 8) } else throw "immediate"
      else if size == 8 then
        if fits32 v.toInt || (m == .mov && toReg) then pure o else throw "immediate does not fit 32 bits"
      else if -2 ^ (8 * size - 1) ≤ v.toInt && v.toInt < 2 ^ (8 * size) then pure { op := .imm (W.ext v 0 (8 * size)) }
      else throw "immediate"
    | _ => pure o
  -- a shift without a count is a shift by 1; test is symmetric; imul by a constant has three operands
  let ops := if countReg && ops.length == 1 then ops ++ [{ op := .imm 1 }] else ops
  let ops := match m, ops with
    | .test, [a, b] => (match b.op with | .mem _ => [b, a] | _ => ops)
    | .imul, [a, b] => (match b.op with | .imm _ => [a, a, b] | _ => ops)
    | _, _ => ops
  return { mn := .s m, ops }

def isVecOp (o : RawOp) : Bool := match o.op with | .v .. | .k _ => true | _ => false

def encodingPrefixes : List String := ["{evex}", "{vex}", "{vex2}", "{vex3}", "{disp8}", "{disp32}", "{load}", "{store}"]

/-- One instruction, with at most one prefix that asks for an encoding. -/
def parseRaw (att : Bool) (line : Str) : P RawInstr := do
  let mut s := line.trim
  let mut evex := false
  let mut vex := false
  if s.head? == some '{' then
    let p := s.takeWhile (· != '}') ++ ['}']
    if !encodingPrefixes.contains (Str.str p) then throw s!"prefix {Str.str p}"
    evex := Str.str p == "{evex}"
    vex := Str.str p == "{vex}"
    s := Str.trim (s.drop p.length)
    if s.head? == some '{' then throw "a second prefix"
  let mn := Str.str (Str.lower (s.takeWhile (!·.isWhitespace)))
  let rest := Str.trim (s.dropWhile (!·.isWhitespace))
  let rest : Str := if mn.startsWith "nop" && rest.take 4 == "%cs:".toList then rest.drop 4 else rest
  if mn == "rep" && (rest == "stosq".toList || rest == "stosq %rax, %es:(%rdi)".toList) then
    return { mn := .s .repStosq, ops := [{ op := .label (.code 0), name := some "." }] }
  let jump := mn.startsWith "j" || mn.startsWith "call"
  let mut ops : List RawOp := []
  let mut mask := 0
  let mut zero := false
  let ts := if rest.isEmpty then [] else rest.splitTop ','
  for (t, n) in ts.zipIdx do
    let (body, k, z, bc) ← decorations t
    -- a mask and {z} stand on the destination only, and {z} with a mask (LLVM drops a {z} that stands alone)
    if ((k != 0 || z) && n != (if att then ts.length - 1 else 0)) || (z && k == 0) then throw "place of a mask"
    let o ← if att then attOperand jump body else intelOperand jump body
    let o ← match o.op, bc with
      | .mem m, true => pure { o with op := .mem { m with bcast := true } }
      | _, true => throw "broadcast of a register"
      | _, false => pure o
    if k != 0 then mask := k
    zero := zero || z
    ops := if att then o :: ops else ops ++ [o]
  let vec : Option (VMn × List Nat) :=
    if (mn == "movq" || mn == "movd") && !ops.any isVecOp then none
    else (vectorTable[mn]?.map (·, [])) <|> VMn.alias mn
  if let some (v, extra) := vec then
    if (v == .vzeroupper || v == .vzeroall) && !ops.isEmpty then throw "operands"
    -- LLVM 18 scales the displacement of vgf2p8affineqb with a broadcast by 1, GNU as by 8
    if v == .vgf2p8affineqb && ops.any (fun o => match o.op with | .mem m => m.bcast | _ => false) then throw "broadcast"
    -- {vex} asks for AVX-IFMA's encoding of vpmadd52: no mask, no zeroing, no broadcast, no zmm, no register from 16 on
    if vex && (!(v == .vpmadd52luq || v == .vpmadd52huq) || mask != 0 || zero ||
        ops.any (fun o => match o.op with | .mem m => m.bcast | .v n w => 16 ≤ n || 256 < w | _ => false)) then throw "{vex}"
    let vops ← ops.mapM fun o => match o.op with
      | .imm x => if -128 ≤ x.toInt && x.toInt < 256 then pure { op := .imm (W.ext x 0 8) } else throw "immediate"
      | _ => pure (o.setSize 0)
    return { mn := .v v, ops := vops ++ extra.map fun n => { op := .imm (BitVec.ofNat 64 n) }, mask, zero, evex, vex }
  if mask != 0 || zero || ops.any isVecOp then throw s!"unknown vector instruction {mn}"
  if mn == "cltq" || mn == "cdqe" then
    if !ops.isEmpty then throw "operands"
    return { mn := .s .movsx, ops := [{ op := .r 0 64 }, { op := .r 0 32 }] }
  if let some m := scalarTable[mn]? then return ← finishScalar m none ops
  if !att then throw s!"unknown instruction {mn}"
  -- AT&T suffixes
  match mn.toList, ops with
  | ['m', 'o', 'v', x, a, b], [d, src] =>
    if let (true, some from_, some to) := (x == 'z' || x == 's', suffixBytes a, suffixBytes b) then
      let src := src.setSize from_
      if d.bytes? != some to || src.bytes? != some from_ then throw "sizes of an extension"
      return { mn := .s (if x == 'z' then .movzx else .movsx), ops := [d, src] }
  | _, _ => pure ()
  match scalarTable[Str.str mn.toList.dropLast]?, suffixBytes mn.back with
  | some m, some n => finishScalar m (some n) ops
  | _, _ => throw s!"unknown instruction {mn}"

/-- One instruction without symbols. -/
def parseInstr (att : Bool) (s : String) : P Instr := do
  (← parseRaw att s.toList).resolve fun n => throw s!"symbol {n}"

def parseInstrATT : String → P Instr := parseInstr true

end Isa.X86
