import Isa.A64.Sem
import Isa.X86.Parse
/-!
# From AArch64 assembler text to instructions

The parser of the subset of GNU assembler text that the AArch64 files use: one instruction, lower case, destination
first; immediates with or without `#`; aliases (`mov`, `cmp`, `lsl`, `cset`, `umull`, ...) are read as the
instructions that they stand for.  It is trusted to read the text as the assembler does; `A64/CrossCheck.lean`
compares it with what the assembler made.  Whatever it does not know it refuses.
-/
namespace Isa.A64
open Core X86

/-! ## Operands -/

inductive Tok where
  | x (n : Reg) (sf : Bool)               -- x0..x30, xzr, sp (64 bits) or w0..w30, wzr, wsp
  | v (n : Nat) (r : Arr)                 -- v3.2d
  | vs (n : Nat) (bytes : Nat)            -- q3, d3, s3, h3, b3
  | vel (n : Nat) (esize i : Nat)         -- v3.d[1]
  | v4b (n i : Nat)                       -- v3.4b[1]
  | list (ns : List Nat) (r : Arr)        -- {v0.2d, v1.2d}
  | listEl (n : Nat) (esize i : Nat)      -- {v0.d}[1]
  | imm (v : Int)
  | shift (s : Shift) (k : Nat)
  | ext (e : Extend) (k : Nat)
  | msl (k : Nat)
  | mem (a : Addr) (pre : Bool)           -- [x0, 16] (pre: with !)
  | cond (c : Cond)
  | name (s : String)
  | z (n : Nat) (esize : Option Nat)        -- z3, z3.d
  | zel (n esize i : Nat)                   -- z3.d[1]
  | zlist (ns : List Nat) (esize : Nat)     -- {z0.d}
  | p (n : Nat) (kind : Char)               -- p1 (' '), p1.b ('b'), p1.d ('d'), p1/z ('z'), p1/m ('m')
  | memvl (n : Reg) (k : Int)               -- [x0, #k, mul vl]
  | zaddr (n m : Nat) (esize k : Nat)       -- [z1.d, z2.d, lsl #k]
  deriving Inhabited

def condNames : List (String × Cond) :=
  [("eq", .eq), ("ne", .ne), ("cs", .cs), ("hs", .cs), ("cc", .cc), ("lo", .cc), ("mi", .mi), ("pl", .pl), ("vs", .vs),
   ("vc", .vc), ("hi", .hi), ("ls", .ls), ("ge", .ge), ("lt", .lt), ("gt", .gt), ("le", .le), ("al", .al), ("nv", .nv)]

def shiftNames : List (String × Shift) := [("lsl", .lsl), ("lsr", .lsr), ("asr", .asr), ("ror", .ror)]

def extNames : List (String × Extend) :=
  [("uxtb", .uxtb), ("uxth", .uxth), ("uxtw", .uxtw), ("uxtx", .uxtx), ("sxtb", .sxtb), ("sxth", .sxth), ("sxtw", .sxtw), ("sxtx", .sxtx)]

def arrNames : List (String × Arr) :=
  [("8b", ⟨8, 8⟩), ("16b", ⟨8, 16⟩), ("4h", ⟨16, 4⟩), ("8h", ⟨16, 8⟩), ("2s", ⟨32, 2⟩), ("4s", ⟨32, 4⟩),
   ("1d", ⟨64, 1⟩), ("2d", ⟨64, 2⟩), ("1q", ⟨128, 1⟩)]

def elNames : List (String × Nat) := [("b", 8), ("h", 16), ("s", 32), ("d", 64)]

def regNum (s : String) : Option Nat := do
  let n ← s.toNat?
  if n < 32 && (s == toString n) then some n else none

def gpr (s : String) : Option Tok :=
  if s == "sp" then some (.x 32 true) else if s == "wsp" then some (.x 32 false)
  else if s == "xzr" then some (.x 31 true) else if s == "wzr" then some (.x 31 false)
  else match s.toList with
    | 'x' :: r => (regNum (String.ofList r)).bind fun n => if n < 31 then some (.x n true) else none
    | 'w' :: r => (regNum (String.ofList r)).bind fun n => if n < 31 then some (.x n false) else none
    | _ => none

def vreg (s : String) : Option Tok :=
  match s.toList with
  | 'v' :: r =>
    match (String.ofList r).splitOn "." with
    | [n, a] => do
      let n ← regNum n
      match arrNames.lookup a with
      | some r => some (.v n r)
      | none =>
        -- an element: d[1]
        match a.splitOn "[" with
        | [e, rest] => do
          let w ← (("4b", 0) :: elNames).lookup e
          if !rest.endsWith "]" then none
          let num := String.ofList rest.toList.dropLast
          let i ← num.toNat?
          if toString i != num then none
          some (if w == 0 then .v4b n i else .vel n w i)
        | _ => none
    | _ => none
  | c :: r =>
    match [('q', 16), ('d', 8), ('s', 4), ('h', 2), ('b', 1)].lookup c with
    | some b => (regNum (String.ofList r)).map (.vs · b)
    | none => none
  | _ => none

/-- Numbers below -2^63 are refused, since assemblers read them modulo 2^64. -/
def parseNum (s : Str) : P Int := do
  let v ← parseInt (Str.trim (match s with | '#' :: r => r | r => r))
  if v < -2 ^ 63 then throw "number too large" else pure v

/-- Offsets from 2^31 on are refused, since assemblers read them modulo 2^32. -/
def offset (v : Int) : P Int := if v.natAbs < 2 ^ 31 then pure v else throw "offset too large"

def zreg (s : String) : Option Tok :=
  match s.toList with
  | 'z' :: r =>
    match (String.ofList r).splitOn "." with
    | [n] => (regNum n).map (.z · none)
    | [n, a] => do
      let n ← regNum n
      match (("q", 128) :: elNames).lookup a with
      | some w => some (.z n (some w))
      | none =>
        match a.splitOn "[" with
        | [e, rest] => do
          let w ← (("q", 128) :: elNames).lookup e
          if !rest.endsWith "]" then none
          let num := String.ofList rest.toList.dropLast
          let i ← num.toNat?
          if toString i != num then none
          some (.zel n w i)
        | _ => none
    | _ => none
  | 'p' :: r =>
    let s := String.ofList r
    let (num, kind) := match s.splitOn "/" with
      | [a, "z"] => (a, 'z') | [a, "m"] => (a, 'm')
      | _ => match s.splitOn "." with
        | [a, "b"] => (a, 'b') | [a, "h"] => (a, 'h') | [a, "s"] => (a, 's') | [a, "d"] => (a, 'd') | _ => (s, ' ')
    (regNum num).bind fun n => if n < 16 then some (.p n kind) else none
  | _ => none

def parseAddr (s : Str) : P Tok := do
  -- s: the text inside the brackets, and whether "!" follows
  let (inner, pre) := match s.reverse with
    | '!' :: ']' :: r => (r.reverse, true)
    | ']' :: r => (r.reverse, false)
    | _ => ([], false)
  let inner := match inner with | '[' :: r => r | r => r
  let parts := (Str.splitTop inner ',').map Str.trim
  -- SVE: [x0, #k, mul vl] and [z1.d, z2.d, lsl #k]
  if let [b, d, e] := parts then
    if Str.str e == "mul vl" then
      match gpr (Str.str b) with
      | some (.x n true) => if pre || n == 31 then throw "address" else return .memvl n (← offset (← parseNum d))
      | _ => throw "address"
    if let (some (.z n (some w)), some (.z m (some w'))) := (zreg (Str.str b), zreg (Str.str d)) then
      let ws := (Str.str e).splitOn " " |>.filter (· != "")
      match ws with
      | ["lsl", k] => if w != w' then throw "address" else return .zaddr n m w (← parseNum k.toList).toNat
      | _ => throw "address"
  if let [b, d] := parts then
    if let (some (.z n (some w)), some (.z m (some w'))) := (zreg (Str.str b), zreg (Str.str d)) then
      if w != w' then throw "address" else return .zaddr n m w 0
  let base (b : Str) : P Reg :=
    match gpr (Str.str b) with
    | some (.x n true) => if n == 31 then throw "xzr as a base" else pure n
    | _ => throw s!"base register: {Str.str b}"
  match parts with
  | [b] => pure (.mem (.off (← base b) 0) pre)
  | [b, d] =>
    match gpr (Str.str d) with
    | some (.x m true) => if pre then throw "write-back with a register" else pure (.mem (.idx (← base b) m .uxtx 0) false)
    | some (.x m false) => throw s!"index register {Str.str d} without extension"
    | _ => pure (.mem (.off (← base b) (← offset (← parseNum d))) pre)
  | [b, d, e] => do
    if pre then throw "write-back with a register"
    let (m, sf) ← match gpr (Str.str d) with
      | some (.x m sf) => if m == 32 then throw "sp as an index" else pure (m, sf)
      | _ => throw s!"index {Str.str d}"
    let ws := (Str.str e).splitOn " " |>.filter (· != "")
    let (kind, k) ← match ws with
      | [kd] => pure (kd, (0 : Int))
      | [kd, a] => do pure (kd, ← parseNum a.toList)
      | _ => throw s!"extension {Str.str e}"
    let ex ← if kind == "lsl" then (if sf then pure Extend.uxtx else throw "lsl of a w register") else
      match extNames.lookup kind with
      | some x => pure x
      | none => throw s!"extension {kind}"
    if (ex == .uxtw || ex == .sxtw) == sf then throw "size of the index register"
    pure (.mem (.idx (← base b) m ex k.toNat) false)
  | _ => throw s!"address {Str.str s}"

def operand (s : Str) : P Tok := do
  let s := Str.trim s
  let str := Str.str s
  if s.head? == some '[' then return ← parseAddr s
  if s.head? == some '{' then
    let inner := ((s.drop 1).reverse.dropWhile (· != '}')).drop 1 |>.reverse
    let rest := Str.trim ((s.reverse.takeWhile (· != '}')).reverse)
    if !rest.isEmpty then
      match vreg (Str.str (Str.trim inner) ++ Str.str rest) with
      | some (.vel n w i) => return .listEl n w i
      | _ => throw s!"list: {str}"
    -- a range as the disassembler prints it: {v30.16b-v31.16b}
    let items := ((Str.splitTop inner ',').map fun t => Str.str (Str.trim t)).flatMap fun it =>
      match (it.splitOn "-").map (·.trimAscii.toString) with
      | [a, b] =>
        let (ka, kb) := ((a.takeWhile Char.isAlpha).toString, (b.takeWhile Char.isAlpha).toString)
        let suf := (a.dropWhile (· != '.')).toString
        match ((a.drop 1).takeWhile Char.isDigit).toString.toNat?, ((b.drop 1).takeWhile Char.isDigit).toString.toNat? with
        | some x, some y => if ka == kb && suf == (b.dropWhile (· != '.')).toString then
            (List.range ((y + 32 - x) % 32 + 1)).map fun i => ka ++ toString ((x + i) % 32) ++ suf else [it]
        | _, _ => [it]
      | _ => [it]
    if let some (.z n (some w)) := items.head?.bind zreg then
      let zs ← items.mapM fun t => match zreg t with
        | some (.z m (some w')) => if w' == w then pure m else throw "list"
        | _ => throw s!"list element {t}"
      return .zlist zs w
    let regs ← items.mapM fun t => match vreg t with
      | some (.v n r) => pure (n, r)
      | _ => throw s!"list element {t}"
    match regs with
    | [] => throw "empty list"
    | (n, r) :: rest =>
      if !rest.all (·.2 == r) then throw "arrangements of a list"
      let ns := regs.map (·.1)
      -- consecutive registers, modulo 32
      if !(ns.zipIdx.all fun (m, i) => m == (n + i) % 32) then throw "list of registers not consecutive"
      return .list ns r
  if let some t := gpr str then return t
  if let some t := zreg str then return t
  if let some t := vreg str then return t
  if let some c := condNames.lookup str then return .cond c
  let ws := str.splitOn " " |>.filter (· != "")
  if let [a, b] := ws then
    if a == "msl" then return .msl (← parseNum b.toList).toNat
    if let some sh := shiftNames.lookup a then return .shift sh (← parseNum b.toList).toNat
    if let some ex := extNames.lookup a then return .ext ex (← parseNum b.toList).toNat
  if let [a] := ws then
    if let some ex := extNames.lookup a then return .ext ex 0
  if s.head? == some '#' || (s.head?.any fun c => c.isDigit || c == '-') then return .imm (← parseNum s)
  if s.all isSymChar then return .name str
  throw s!"operand not understood: {str}"

/-! ## Immediates of logical instructions -/

/-- The bit pattern of an immediate of a logical instruction, if it can be encoded: a run of ones, rotated,
repeated in elements of 2, 4, .., 64 bits. -/
def bitmaskOk (w : Nat) (v : Nat) : Bool :=
  v < 2 ^ w && v != 0 && v != 2 ^ w - 1 &&
  [2, 4, 8, 16, 32, 64].any fun e =>
    e ≤ w &&
    let el := v % 2 ^ e
    (List.range (w / e)).all (fun i => (v / 2 ^ (e * i)) % 2 ^ e == el) &&
    -- el is a rotation of a run of ones
    (List.range e).any fun r =>
      let rot := ((el * 2 ^ r) % 2 ^ e) + el / 2 ^ (e - r)
      (rot &&& (rot + 1)) == 0

/-! ## Instructions -/

structure Ops where
  t : List Tok
  raw : List RawOp := []

def rawOf (i : Ins) (extra : List RawOp := []) : RawInstr := { mn := .a i, ops := extra }

def gp : Tok → P (Reg × Bool)
  | .x n sf => pure (n, sf)
  | _ => throw "general register expected"

def gpw (sf : Bool) (t : Tok) : P Reg := do
  let (n, s) ← gp t
  if s != sf then throw "registers of different widths" else pure n

def immOf : Tok → P Int
  | .imm v => pure v
  | _ => throw "immediate expected"

def noSp (n : Reg) : P Reg := if n == 32 then throw "sp is not allowed here" else pure n

/-- The second source of add and sub: immediate (with lsl 12), shifted register, or extended register. -/
def arithSrc (sf : Bool) (useSp : Bool) (ts : List Tok) : P Src := do
  let w := width sf
  match ts with
  | [.imm v] =>
      if v < 0 || 4096 ≤ v then throw "immediate of add or sub" else pure (.imm (BitVec.ofInt 64 v))
  | [.imm v, .shift .lsl 12] =>
      if v < 0 || 4096 ≤ v then throw "immediate of add or sub" else pure (.imm (BitVec.ofInt 64 (v * 4096)))
  | [.imm _, .shift .lsl 0] => throw "lsl 0 of an immediate"
  | [.x m s] => do
      if useSp then
        -- with sp among the operands the assembler takes the extended form
        if s != sf then throw "width" else pure (.ext (← noSp m) (if sf then .uxtx else .uxtw) 0)
      else if s != sf then throw "width" else pure (.reg (← noSp m) .lsl 0)
  | [.x m s, .shift sh k] =>
      if s != sf || sh == .ror || w ≤ k || useSp then throw "shifted register" else pure (.reg (← noSp m) sh k)
  | [.x m s, .ext e k] => do
      if 4 < k then throw "extension shift" else
      let wideE := e == .uxtx || e == .sxtx
      if (wideE && !s) || (!wideE && s) || (!sf && wideE) then throw "width of an extended register" else
      pure (.ext (← noSp m) e k)
  | _ => throw "second operand"

/-- The encodable values of a move of a wide immediate: movz, movn, then a logical immediate. -/
def movImm (sf : Bool) (d : Reg) (v : Int) : P Ins := do
  let w := width sf
  let u := (v % 2 ^ w).toNat
  if v < -(2 ^ (w - 1) : Int) || 2 ^ w ≤ v then throw "immediate of mov" else
  let chunk := fun (x : Nat) => (List.range (w / 16)).find? fun h => x % 2 ^ (16 * h) == 0 && x / 2 ^ (16 * h) < 2 ^ 16
  match chunk u with
  | some h => pure (.movw .movz sf d (u / 2 ^ (16 * h)) h)
  | none =>
    let nu := 2 ^ w - 1 - u
    match chunk nu with
    | some h => if !sf && nu / 2 ^ (16 * h) == 0xffff then throw "mov" else pure (.movw .movn sf d (nu / 2 ^ (16 * h)) h)
    | none => if bitmaskOk w u then pure (.logic .orr false false sf d 31 (.imm (BitVec.ofNat 64 u))) else throw "immediate of mov"

def logicSrc (sf : Bool) (ts : List Tok) : P Src := do
  let w := width sf
  match ts with
  | [.imm v] =>
      let u := v.toNat
      if v < 0 || !bitmaskOk w u then throw "logical immediate" else pure (.imm (BitVec.ofNat 64 u))
  | [.x m s] => if s != sf then throw "width" else pure (.reg (← noSp m) .lsl 0)
  | [.x m s, .shift sh k] => if s != sf || w ≤ k then throw "shifted register" else pure (.reg (← noSp m) sh k)
  | _ => throw "second operand of a logical instruction"

def arithNames : List (String × Bool × Bool) :=
  [("add", false, false), ("adds", false, true), ("sub", true, false), ("subs", true, true)]

def logicNames : List (String × Logic × Bool × Bool) :=
  [("and", .and, false, false), ("ands", .and, true, false), ("orr", .orr, false, false), ("eor", .eor, false, false),
   ("bic", .and, false, true), ("bics", .and, true, true), ("orn", .orr, false, true), ("eon", .eor, false, true)]

def loadNames : List (String × Nat × Bool) :=
  [("ldr", 0, false), ("ldur", 0, false), ("ldrb", 1, false), ("ldurb", 1, false), ("ldrh", 2, false), ("ldurh", 2, false),
   ("ldrsb", 1, true), ("ldursb", 1, true), ("ldrsh", 2, true), ("ldursh", 2, true), ("ldrsw", 4, true), ("ldursw", 4, true)]

def storeNames : List (String × Nat) := [("str", 0), ("stur", 0), ("strb", 1), ("sturb", 1), ("strh", 2), ("sturh", 2)]

/-- The address of a load or store: the bracket, and the post-index if one follows. -/
def addrOf (ts : List Tok) : P Addr :=
  match ts with
  | [.mem a pre] =>
      match a, pre with
      | .off n d, true => pure (.pre n d)
      | a, _ => pure a
  | [.mem (.off n 0) false, .imm d] => (.post n ·) <$> offset d
  | _ => throw "address"

def vOp3 : List (String × V3) :=
  [("add", .add), ("sub", .sub), ("mul", .mul), ("mla", .mla), ("mls", .mls), ("and", .and), ("orr", .orr), ("eor", .eor),
   ("bic", .bic), ("orn", .orn), ("bsl", .bsl), ("bit", .bit), ("bif", .bif), ("cmeq", .cmeq), ("cmhi", .cmhi),
   ("cmhs", .cmhs), ("cmgt", .cmgt), ("cmge", .cmge), ("cmtst", .cmtst), ("ushl", .ushl), ("sshl", .sshl), ("srshl", .srshl),
   ("addp", .addp), ("zip1", .zip1), ("zip2", .zip2), ("uzp1", .uzp1), ("uzp2", .uzp2), ("trn1", .trn1), ("trn2", .trn2),
   ("fadd", .fadd), ("fsub", .fsub), ("fmul", .fmul), ("fmla", .fmla), ("fmls", .fmls),
   ("sqdmulh", .sqdmulh), ("sqrdmulh", .sqrdmulh), ("uhadd", .uhadd), ("umax", .umax), ("umin", .umin)]

def vAcrossNames : List (String × VAcross) := [("uaddlv", .uaddlv), ("umaxv", .umaxv)]

def vLongNames : List (String × VLong) :=
  [("umull", .umull), ("smull", .smull), ("umlal", .umlal), ("smlal", .smlal), ("umlsl", .umlsl), ("smlsl", .smlsl),
   ("uaddl", .uaddl), ("saddl", .saddl), ("usubl", .usubl), ("ssubl", .ssubl), ("uaddw", .uaddw), ("saddw", .saddw),
   ("usubw", .usubw), ("ssubw", .ssubw)]

def vShiftNames : List (String × VShift) :=
  [("shl", .shl), ("ushr", .ushr), ("sshr", .sshr), ("usra", .usra), ("ssra", .ssra), ("sli", .sli), ("sri", .sri),
   ("ushll", .ushll), ("sshll", .sshll), ("shrn", .shrn), ("srsra", .srsra), ("rshrn", .rshrn), ("urshr", .urshr)]

def vUnaryNames : List (String × VUnary) :=
  [("neg", .neg), ("not", .not), ("mvn", .not), ("rev64", .rev64), ("rev32", .rev32), ("rev16", .rev16), ("xtn", .xtn),
   ("uaddlp", .uaddlp), ("uadalp", .uadalp), ("fneg", .fneg), ("abs", .abs), ("cnt", .cnt)]

/-- Strips a trailing "2" (the forms on upper halves). -/
def upperOf (mn : String) : String × Bool :=
  if mn.endsWith "2" && !(mn == "zip2" || mn == "uzp2" || mn == "trn2") then (String.ofList mn.toList.dropLast, true) else (mn, false)

def mslLane (r : Arr) (v : Int) (sh : Nat) : P W :=
  if v < 0 || 256 ≤ v || r.esize != 32 || !(sh == 8 || sh == 16) then throw "msl" else
  pure (BitVec.ofNat 64 (((v.toNat + 1) * 2 ^ sh - 1) * 0x0000000100000001))

def structAddr (size : Nat) (ts : List Tok) : P Addr :=
  match ts with
  | [.mem (.off n 0) false] => pure (.off n 0)
  | [.mem (.off n 0) false, .imm d] => if d == size then pure (.post n d) else throw "post-index"
  | _ => throw "address"

/-- A 64-bit lane pattern of movi. -/
def moviLane (r : Arr) (v : Int) (sh : Nat) : P W := do
  if v < 0 then throw "movi" else
  let u := v.toNat
  match r.esize with
  | 64 =>
      -- each byte all ones or zero
      if sh != 0 || 2 ^ 64 ≤ u || !(List.range 8).all (fun i => let b := u / 2 ^ (8 * i) % 256; b == 0 || b == 255) then throw "movi" else
      pure (BitVec.ofNat 64 u)
  | 8 => if 256 ≤ u || sh != 0 then throw "movi" else pure (BitVec.ofNat 64 (u * 0x0101010101010101))
  | 16 => if 256 ≤ u || !(sh == 0 || sh == 8) then throw "movi" else pure (BitVec.ofNat 64 (u * 2 ^ sh * 0x0001000100010001))
  | 32 => if 256 ≤ u || !(sh == 0 || sh == 8 || sh == 16 || sh == 24) then throw "movi" else
      pure (BitVec.ofNat 64 (u * 2 ^ sh * 0x0000000100000001))
  | _ => throw "movi"

/-- SVE instructions, for a vector length `vl` (0: the file states none, and SVE is refused). -/
def parseSve (vl : Nat) (mn : String) (ts : List Tok) : P (Option Ins) := do
  let sve := ts.any fun | .z .. | .zel .. | .zlist .. | .p .. | .zaddr .. => true | _ => false
  if !sve then return none
  if !(vl == 128 || vl == 256 || vl == anyVl) then throw "SVE without a vector length (a line #@ vl 128, 256 or any)"
  let zaddr (t : Tok) (unit : Nat) : P Addr := match t with
    | .memvl n k => pure (.off n (k * unit))
    | .mem (.off n d) false => if d == 0 then pure (.off n 0) else throw "SVE address"
    | _ => throw "SVE address"
  let byteAddr (t : Tok) : P Addr := match t with
    | .mem (.off n d) false => pure (.off n d)
    | _ => throw "SVE address"
  let z3 := [("add", Z3.add), ("sub", .sub), ("mul", .mul), ("fadd", .fadd), ("fsub", .fsub), ("trn1", .trn1), ("trn2", .trn2),
             ("zip1", .zip1), ("zip2", .zip2), ("uzp1", .uzp1), ("uzp2", .uzp2), ("and", .and), ("orr", .orr), ("eor", .eor), ("bic", .bic),
             ("smulh", .smulh), ("umulh", .umulh), ("sqrdmulh", .sqrdmulh), ("sqrdmlah", .sqrdmlah)]
  let zp := [("add", ZP.add), ("sub", .sub), ("mla", .mla), ("mls", .mls), ("fmla", .fmla), ("fmls", .fmls), ("and", .and), ("orr", .orr), ("eor", .eor),
             ("mul", .mul), ("lsl", .lsl), ("lsr", .lsr), ("asr", .asr)]
  let logicImm (op : Logic) (d w n w' : Nat) (v : Int) : P (Option Ins) :=
    if w != w' || d != n || 64 < w then throw mn else
    if v < 0 || !bitmaskOk w v.toNat then throw "immediate" else
    pure (some (.zlogicImm vl op w d (BitVec.ofNat 64 (List.range (64 / w) |>.foldl (fun a i => a + v.toNat * 2 ^ (w * i)) 0))))
  let sh := [("lsl", ZShift.lsl), ("lsr", .lsr), ("asr", .asr), ("ssra", .ssra), ("usra", .usra)]
  let pl := [("and", PLogic.and), ("bic", .bic), ("orr", .orr), ("eor", .eor)]
  match mn, ts with
  | "ptrue", [.p n k] => do let w ← elNames.lookup (toString k) |>.getDM (throw "ptrue"); return some (.ptrue vl n w 0)
  | "ptrue", [.p n k, .name pat] => do
      let w ← (elNames.lookup (toString k)).getDM (throw "ptrue")
      if pat == "all" then return some (.ptrue vl n w 0)
      match (pat.drop 2).toString.toNat? with
      | some c => if pat.startsWith "vl" && 0 < c && c ≤ 8 then return some (.ptrue vl n w c) else throw "pattern"
      | none => throw "pattern"
  | "pfalse", [.p n 'b'] => return some (.pfalse n)
  | _, [.p d 'b', .p g 'z', .p n 'b', .p m 'b'] =>
      match pl.lookup mn with
      | some op => return some (.plogic op d g n m)
      | none => throw s!"predicate instruction {mn}"
  | "ld1d", [.zlist [t] 64, .p g 'z', a] => return some (.zload vl .ld1d t g (← zaddr a (vl / 8)))
  | "ld1rd", [.zlist [t] 64, .p g 'z', a] => return some (.zload vl .ld1rd t g (← byteAddr a))
  | "ld1rsb", [.zlist [t] 64, .p g 'z', a] => return some (.zload vl .ld1rsb t g (← byteAddr a))
  | "ld1rb", [.zlist [t] 64, .p g 'z', a] => return some (.zload vl .ld1rb t g (← byteAddr a))
  | "ldr", [.z t none, a] => return some (.zldr vl t (← zaddr a (vl / 8)))
  | "str", [.z t none, a] => return some (.zstr vl t (← zaddr a (vl / 8)))
  | "ldr", [.p n ' ', a] => return some (.pldr vl n (← zaddr a (vl / 64)))
  | "str", [.p n ' ', a] => return some (.pstr vl n (← zaddr a (vl / 64)))
  | "ld1rqd", [.zlist [t] 64, .p g 'z', a] => return some (.zload vl .ld1rqd t g (← byteAddr a))
  | "dup", [.z d (some 128), .zel n 128 i] => return some (.zdupQ vl d n i)
  | "mov", [.z d (some 128), .zel n 128 i] => return some (.zdupQ vl d n i)
  | _, .z _ (some 128) :: _ => throw s!"SVE instruction on 128-bit elements: {mn}"
  | "fmla", [.z d (some 64), .z n (some 64), .zel m 64 i] => return some (.zfmaEl vl false d n m i)
  | "fmls", [.z d (some 64), .z n (some 64), .zel m 64 i] => return some (.zfmaEl vl true d n m i)
  | "cadd", [.z d (some w), .z n (some w'), .z m (some w''), .imm r] =>
      if w != w' || w != w'' || d != n || !(r == 90 || r == 270) then throw "cadd" else return some (.zcadd vl (r == 270) w d m)
  | "splice", [.z d (some w), .p g ' ', .z n (some w'), .z m (some w'')] =>
      if w != w' || w != w'' || d != n then throw "splice" else return some (.zsplice vl w d g m)
  | _, [.p d k, .p g 'z', .z n (some w), .imm v] =>
      if !(mn == "cmpeq" || mn == "cmpne") || elNames.lookup (toString k) != some w || v < -16 || 15 < v then throw s!"comparison {mn}" else
      return some (.zcmpImm vl (mn == "cmpne") w d g n (BitVec.ofInt 64 v))
  | _, [.p d k, .p n k', .p m k''] => do
      let w ← (elNames.lookup (toString k)).getDM (throw mn)
      if !(mn == "trn1" || mn == "trn2") || k != k' || k != k'' then throw s!"predicate instruction {mn}" else
      return some (.ptrn vl (mn == "trn2") w d n m)
  | "movprfx", [.z d none, .z n none] => return some (.zmov vl d n)
  | "mov", [.z d (some w), .z n (some w')] => if w != w' then throw "mov" else return some (.zmov vl d n)
  | "orr", [.z d (some w), .z n (some w'), .z m (some w'')] =>
      if w != w' || w != w'' then throw "orr" else return some (if n == m then .zmov vl d n else .z3 vl .orr w d n m)
  | "sel", [.z d (some w), .p g ' ', .z n (some w'), .z m (some w'')] =>
      if w != w' || w != w'' then throw "sel" else return some (.zsel vl w d g n m)
  | "dup", [.z d (some w), .zel n w' i] => if w != w' then throw "dup" else return some (.zdupEl vl w d n i)
  | "mov", [.z d (some w), .zel n w' i] => if w != w' then throw "mov" else return some (.zdupEl vl w d n i)
  | "dup", [.z d (some w), .imm v] => return some (.zdupImm vl w d (BitVec.ofInt 64 v))
  | "dupm", [.z d (some 64), .imm v] => if v < 0 || !bitmaskOk 64 v.toNat then throw "immediate" else return some (.zdupImm vl 64 d (BitVec.ofInt 64 v))
  | "mov", [.z d (some w), .imm v] => return some (.zdupImm vl w d (BitVec.ofInt 64 v))
  | "dup", [.z d (some w), .x n _] => return some (.zdupGen vl w d n)
  | "mov", [.z d (some w), .x n _] => return some (.zdupGen vl w d n)
  | "adr", [.z d (some w), .zaddr n m w' k] => if w != w' then throw "adr" else return some (.zadr vl w d n m k)
  | "tbl", [.z d (some w), .zlist [n] w', .z m (some w'')] => if w != w' || w != w'' then throw "tbl" else return some (.ztbl vl false w d n m)
  | "tbx", [.z d (some w), .z n (some w'), .z m (some w'')] => if w != w' || w != w'' then throw "tbx" else return some (.ztbl vl true w d n m)
  | "ext", [.z d (some 8), .z n (some 8), .z m (some 8), .imm k] => if d != n then throw "ext" else return some (.zext vl d n m k.toNat)
  | "neg", [.z d (some w), .p g 'm', .z n (some w')] => if w != w' then throw "neg" else return some (.zp vl .neg w d g n n)
  | "scvtf", [.z d (some 64), .p g 'm', .z n (some 64)] => return some (.zp vl .scvtf 64 d g n n)
  | "and", [.z d (some w), .z n (some w'), .imm v] => logicImm .and d w n w' v
  | "orr", [.z d (some w), .z n (some w'), .imm v] => logicImm .orr d w n w' v
  | "eor", [.z d (some w), .z n (some w'), .imm v] => logicImm .eor d w n w' v
  | "add", [.z d (some w), .z n (some w'), .imm v] =>
      if w != w' || d != n || v < 0 || 255 < v then throw "add" else return some (.zarithImm vl false w d v.toNat)
  | "sub", [.z d (some w), .z n (some w'), .imm v] =>
      if w != w' || d != n || v < 0 || 255 < v then throw "sub" else return some (.zarithImm vl true w d v.toNat)
  | _, [.z d (some w), .p g 'm', .z n (some w'), .z m (some w'')] =>
      match zp.lookup mn with
      | some op =>
        if w != w' || w != w'' then throw "arrangement" else
        -- but for the multiply-adds the destination is the first source
        if !(op == .mla || op == .mls || op == .fmla || op == .fmls) then
          (if d != n then throw "destructive form" else return some (.zp vl op w d g m m))
        else return some (.zp vl op w d g n m)
      | none => throw s!"SVE instruction {mn}"
  | _, [.z d (some w), .z n (some w'), .z m (some w'')] =>
      match z3.lookup mn with
      | some op => if w != w' || w != w'' then throw "arrangement" else return some (.z3 vl op w d n m)
      | none => throw s!"SVE instruction {mn}"
  | _, [.z d (some w), .z n (some w'), .imm k] =>
      match sh.lookup mn with
      | some op => if w != w' || k < 0 then throw "arrangement" else return some (.zshift vl op w d n k.toNat)
      | none => throw s!"SVE instruction {mn}"
  | _, _ => throw s!"SVE instruction or operands: {mn}"

def parseA64 (mn : String) (ts : List Tok) (vl : Nat := 0) : P RawInstr := do
  let one := fun (i : Ins) => pure (rawOf i)
  if let some i ← parseSve vl mn ts then return rawOf i
  let lbl := fun (i : Ins) (s : String) => pure (rawOf i [{ op := .label (.code 0), name := some s }])
  -- conditional branches
  if mn.startsWith "b." then
    match condNames.lookup (mn.drop 2).toString, ts with
    | some c, [.name s] => return ← lbl (.bcond c) s
    | _, _ => throw s!"branch {mn}"
  match mn, ts with
  | "nop", [] => one .nop
  | "udf", [.imm 0] => one .udf
  | "brk", [.imm _] => one .udf
  | "rdvl", [.x d true, .imm k] =>
      if !(vl == 128 || vl == 256) || k < -32 || 31 < k then throw "rdvl" else one (.rdvl vl d k)
  | "bti", [.name "c"] => one .nop
  | "sb", [] | ".inst", [.imm 0xd50330ff] => one (.barrier .sb)
  | "dsb", [.name "nsh"] => one (.barrier .dsb)
  | "isb", [] => one (.barrier .isb)
  | "b", [.name s] => lbl .b s
  | "bl", [.name s] => lbl .bl s
  | "br", [.x n true] => one (.br false n)
  | "blr", [.x n true] => one (.br true n)
  | "adrp", [.x d true, .name s] => do pure (rawOf (.adrp (← noSp d)) [{ op := .mem { sym := some (.code 0) }, name := some s }])
  | "udiv", [.x d sf, .x n sf', .x m sf''] => if sf != sf' || sf != sf'' then throw "udiv" else one (.udiv sf d n m)
  | "aese", [.v d ⟨8, 16⟩, .v n ⟨8, 16⟩] => one (.aes false d n)
  | "aesd", [.v d ⟨8, 16⟩, .v n ⟨8, 16⟩] => one (.aes true d n)
  | "aesmc", [.v d ⟨8, 16⟩, .v n ⟨8, 16⟩] => one (.aesmc false d n)
  | "aesimc", [.v d ⟨8, 16⟩, .v n ⟨8, 16⟩] => one (.aesmc true d n)
  | "pmull", [.v d ⟨128, 1⟩, .v n ⟨64, 1⟩, .v m ⟨64, 1⟩] => one (.pmull false d n m)
  | "pmull2", [.v d ⟨128, 1⟩, .v n ⟨64, 2⟩, .v m ⟨64, 2⟩] => one (.pmull true d n m)
  | "sdot", [.v d ⟨32, k⟩, .v n r, .v m r'] | "udot", [.v d ⟨32, k⟩, .v n r, .v m r'] =>
      if r != ⟨8, 4 * k⟩ || r' != r then throw "arrangement" else one (.dot (mn == "sdot") (k == 4) d n m none)
  | "sdot", [.v d ⟨32, k⟩, .v n r, .v4b m i] | "udot", [.v d ⟨32, k⟩, .v n r, .v4b m i] =>
      if r != ⟨8, 4 * k⟩ then throw "arrangement" else one (.dot (mn == "sdot") (k == 4) d n m (some i))
  | "ret", [] => one .ret
  | "ret", [.x 30 true] => one .ret
  | "cbz", [.x n sf, .name s] => do lbl (.cbz false sf (← noSp n)) s
  | "cbnz", [.x n sf, .name s] => do lbl (.cbz true sf (← noSp n)) s
  | "tbz", [.x n sf, .imm b, .name s] => do
      if b < 0 || (if sf then 64 else 32) ≤ b then throw "bit" else lbl (.tbz false (← noSp n) b.toNat) s
  | "tbnz", [.x n sf, .imm b, .name s] => do
      if b < 0 || (if sf then 64 else 32) ≤ b then throw "bit" else lbl (.tbz true (← noSp n) b.toNat) s
  | "fastp_adr", [.x d true, .name s] => do
      pure (rawOf (.adr (← noSp d)) [{ op := .mem { sym := some (.code 0) }, name := some s }])
  -- moves
  | "mov", [.x d sf, .x n sf'] => do
      if sf != sf' then throw "widths of mov"
      if d == 32 || n == 32 then one (.addsub false false sf d n (.imm 0))
      else one (.logic .orr false false sf d 31 (.reg n .lsl 0))
  | "mov", [.x d sf, .imm v] => do one (← movImm sf (← noSp d) v)
  | "movz", [.x d sf, .imm v] => do one (.movw .movz sf (← noSp d) v.toNat 0)
  | "movz", [.x d sf, .imm v, .shift .lsl k] => do one (.movw .movz sf (← noSp d) v.toNat (k / 16))
  | "movn", [.x d sf, .imm v] => do one (.movw .movn sf (← noSp d) v.toNat 0)
  | "movn", [.x d sf, .imm v, .shift .lsl k] => do one (.movw .movn sf (← noSp d) v.toNat (k / 16))
  | "movk", [.x d sf, .imm v] => do one (.movw .movk sf (← noSp d) v.toNat 0)
  | "movk", [.x d sf, .imm v, .shift .lsl k] => do
      if k % 16 != 0 then throw "shift of movk" else one (.movw .movk sf (← noSp d) v.toNat (k / 16))
  | "mvn", .x d sf :: rest => do one (.logic .orr false true sf (← noSp d) 31 (← logicSrc sf rest))
  -- arithmetic
  | "cmp", .x n sf :: rest => do one (.addsub true true sf 31 n (← arithSrc sf (n == 32) rest))
  | "cmn", .x n sf :: rest => do one (.addsub false true sf 31 n (← arithSrc sf (n == 32) rest))
  | "neg", .x d sf :: rest => do one (.addsub true false sf (← noSp d) 31 (← arithSrc sf false rest))
  | "negs", .x d sf :: rest => do one (.addsub true true sf (← noSp d) 31 (← arithSrc sf false rest))
  | "ngc", [.x d sf, .x m sf'] => do if sf != sf' then throw "width" else one (.adcsbc true false sf (← noSp d) 31 (← noSp m))
  | "ngcs", [.x d sf, .x m sf'] => do if sf != sf' then throw "width" else one (.adcsbc true true sf (← noSp d) 31 (← noSp m))
  | "tst", .x n sf :: rest => do one (.logic .and true false sf 31 (← noSp n) (← logicSrc sf rest))
  | "lsl", [.x d sf, .x n sf', .imm k] => do
      let w := width sf
      if sf != sf' || k < 0 || w ≤ k then throw "lsl" else
      one (.bitfield .ubfm sf (← noSp d) (← noSp n) ((w - k.toNat) % w) (w - 1 - k.toNat))
  | "lsr", [.x d sf, .x n sf', .imm k] => do
      if sf != sf' || k < 0 || width sf ≤ k then throw "lsr" else one (.bitfield .ubfm sf (← noSp d) (← noSp n) k.toNat (width sf - 1))
  | "asr", [.x d sf, .x n sf', .imm k] => do
      if sf != sf' || k < 0 || width sf ≤ k then throw "asr" else one (.bitfield .sbfm sf (← noSp d) (← noSp n) k.toNat (width sf - 1))
  | "ror", [.x d sf, .x n sf', .imm k] => do
      if sf != sf' || k < 0 || width sf ≤ k then throw "ror" else one (.extr sf (← noSp d) (← noSp n) (← noSp n) k.toNat)
  | "ubfx", [.x d sf, .x n _, .imm lsb, .imm w] => do
      if lsb < 0 || w < 1 || width sf < lsb + w then throw "ubfx" else
      one (.bitfield .ubfm sf (← noSp d) (← noSp n) lsb.toNat (lsb + w - 1).toNat)
  | "sbfx", [.x d sf, .x n _, .imm lsb, .imm w] => do
      if lsb < 0 || w < 1 || width sf < lsb + w then throw "sbfx" else
      one (.bitfield .sbfm sf (← noSp d) (← noSp n) lsb.toNat (lsb + w - 1).toNat)
  | "ubfiz", [.x d sf, .x n _, .imm lsb, .imm w] => do
      if lsb < 0 || w < 1 || width sf < lsb + w then throw "ubfiz" else
      one (.bitfield .ubfm sf (← noSp d) (← noSp n) ((width sf - lsb.toNat) % width sf) (w - 1).toNat)
  | "sbfiz", [.x d sf, .x n _, .imm lsb, .imm w] => do
      if lsb < 0 || w < 1 || width sf < lsb + w then throw "sbfiz" else
      one (.bitfield .sbfm sf (← noSp d) (← noSp n) ((width sf - lsb.toNat) % width sf) (w - 1).toNat)
  | "bfi", [.x d sf, .x n _, .imm lsb, .imm w] => do
      if lsb < 0 || w < 1 || width sf < lsb + w then throw "bfi" else
      one (.bitfield .bfm sf (← noSp d) (← noSp n) ((width sf - lsb.toNat) % width sf) (w - 1).toNat)
  | "bfxil", [.x d sf, .x n _, .imm lsb, .imm w] => do
      if lsb < 0 || w < 1 || width sf < lsb + w then throw "bfxil" else
      one (.bitfield .bfm sf (← noSp d) (← noSp n) lsb.toNat (lsb + w - 1).toNat)
  | "ubfm", [.x d sf, .x n _, .imm r, .imm s] => do one (.bitfield .ubfm sf (← noSp d) (← noSp n) r.toNat s.toNat)
  | "sbfm", [.x d sf, .x n _, .imm r, .imm s] => do one (.bitfield .sbfm sf (← noSp d) (← noSp n) r.toNat s.toNat)
  | "bfm", [.x d sf, .x n _, .imm r, .imm s] => do one (.bitfield .bfm sf (← noSp d) (← noSp n) r.toNat s.toNat)
  | "uxtb", [.x d false, .x n false] => do one (.bitfield .ubfm false (← noSp d) (← noSp n) 0 7)
  | "uxth", [.x d false, .x n false] => do one (.bitfield .ubfm false (← noSp d) (← noSp n) 0 15)
  | "sxtb", [.x d sf, .x n false] => do one (.bitfield .sbfm sf (← noSp d) (← noSp n) 0 7)
  | "sxth", [.x d sf, .x n false] => do one (.bitfield .sbfm sf (← noSp d) (← noSp n) 0 15)
  | "sxtw", [.x d true, .x n false] => do one (.bitfield .sbfm true (← noSp d) (← noSp n) 0 31)
  | "extr", [.x d sf, .x n _, .x m _, .imm k] => do one (.extr sf (← noSp d) (← noSp n) (← noSp m) k.toNat)
  | "lsl", [.x d sf, .x n _, .x m _] => do one (.shiftv .lsl sf (← noSp d) (← noSp n) (← noSp m))
  | "lsr", [.x d sf, .x n _, .x m _] => do one (.shiftv .lsr sf (← noSp d) (← noSp n) (← noSp m))
  | "asr", [.x d sf, .x n _, .x m _] => do one (.shiftv .asr sf (← noSp d) (← noSp n) (← noSp m))
  | "ror", [.x d sf, .x n _, .x m _] => do one (.shiftv .ror sf (← noSp d) (← noSp n) (← noSp m))
  | "lslv", [.x d sf, .x n _, .x m _] => do one (.shiftv .lsl sf (← noSp d) (← noSp n) (← noSp m))
  | "lsrv", [.x d sf, .x n _, .x m _] => do one (.shiftv .lsr sf (← noSp d) (← noSp n) (← noSp m))
  | "asrv", [.x d sf, .x n _, .x m _] => do one (.shiftv .asr sf (← noSp d) (← noSp n) (← noSp m))
  | "rorv", [.x d sf, .x n _, .x m _] => do one (.shiftv .ror sf (← noSp d) (← noSp n) (← noSp m))
  | "mul", [.x d sf, .x n _, .x m _] => do one (.madd false sf (← noSp d) (← noSp n) (← noSp m) 31)
  | "mneg", [.x d sf, .x n _, .x m _] => do one (.madd true sf (← noSp d) (← noSp n) (← noSp m) 31)
  | "madd", [.x d sf, .x n _, .x m _, .x a _] => do one (.madd false sf (← noSp d) (← noSp n) (← noSp m) (← noSp a))
  | "msub", [.x d sf, .x n _, .x m _, .x a _] => do one (.madd true sf (← noSp d) (← noSp n) (← noSp m) (← noSp a))
  | "umulh", [.x d true, .x n true, .x m true] => do one (.mulh false (← noSp d) (← noSp n) (← noSp m))
  | "smulh", [.x d true, .x n true, .x m true] => do one (.mulh true (← noSp d) (← noSp n) (← noSp m))
  | "umull", [.x d true, .x n false, .x m false] => do one (.maddl false false (← noSp d) (← noSp n) (← noSp m) 31)
  | "smull", [.x d true, .x n false, .x m false] => do one (.maddl true false (← noSp d) (← noSp n) (← noSp m) 31)
  | "umnegl", [.x d true, .x n false, .x m false] => do one (.maddl false true (← noSp d) (← noSp n) (← noSp m) 31)
  | "smnegl", [.x d true, .x n false, .x m false] => do one (.maddl true true (← noSp d) (← noSp n) (← noSp m) 31)
  | "umaddl", [.x d true, .x n false, .x m false, .x a true] => do one (.maddl false false (← noSp d) (← noSp n) (← noSp m) (← noSp a))
  | "smaddl", [.x d true, .x n false, .x m false, .x a true] => do one (.maddl true false (← noSp d) (← noSp n) (← noSp m) (← noSp a))
  | "umsubl", [.x d true, .x n false, .x m false, .x a true] => do one (.maddl false true (← noSp d) (← noSp n) (← noSp m) (← noSp a))
  | "smsubl", [.x d true, .x n false, .x m false, .x a true] => do one (.maddl true true (← noSp d) (← noSp n) (← noSp m) (← noSp a))
  | "csel", [.x d sf, .x n _, .x m _, .cond c] => do one (.csel .csel sf (← noSp d) (← noSp n) (← noSp m) c)
  | "csinc", [.x d sf, .x n _, .x m _, .cond c] => do one (.csel .csinc sf (← noSp d) (← noSp n) (← noSp m) c)
  | "csinv", [.x d sf, .x n _, .x m _, .cond c] => do one (.csel .csinv sf (← noSp d) (← noSp n) (← noSp m) c)
  | "csneg", [.x d sf, .x n _, .x m _, .cond c] => do one (.csel .csneg sf (← noSp d) (← noSp n) (← noSp m) c)
  | "cset", [.x d sf, .cond c] => do
      if c == .al || c == .nv then throw "cset al" else one (.csel .csinc sf (← noSp d) 31 31 c.invert)
  | "csetm", [.x d sf, .cond c] => do
      if c == .al || c == .nv then throw "csetm al" else one (.csel .csinv sf (← noSp d) 31 31 c.invert)
  | "cinc", [.x d sf, .x n _, .cond c] => do
      if c == .al || c == .nv then throw "cinc al" else one (.csel .csinc sf (← noSp d) (← noSp n) (← noSp n) c.invert)
  | "cinv", [.x d sf, .x n _, .cond c] => do
      if c == .al || c == .nv then throw "cinv al" else one (.csel .csinv sf (← noSp d) (← noSp n) (← noSp n) c.invert)
  | "cneg", [.x d sf, .x n _, .cond c] => do
      if c == .al || c == .nv then throw "cneg al" else one (.csel .csneg sf (← noSp d) (← noSp n) (← noSp n) c.invert)
  | "ccmp", [.x n sf, .x m _, .imm f, .cond c] => do one (.ccmp false sf (← noSp n) (.reg (← noSp m) .lsl 0) f.toNat c)
  | "ccmp", [.x n sf, .imm v, .imm f, .cond c] => do one (.ccmp false sf (← noSp n) (.imm (BitVec.ofInt 64 v)) f.toNat c)
  | "ccmn", [.x n sf, .x m _, .imm f, .cond c] => do one (.ccmp true sf (← noSp n) (.reg (← noSp m) .lsl 0) f.toNat c)
  | "ccmn", [.x n sf, .imm v, .imm f, .cond c] => do one (.ccmp true sf (← noSp n) (.imm (BitVec.ofInt 64 v)) f.toNat c)
  | "clz", [.x d sf, .x n _] => do one (.unary .clz sf (← noSp d) (← noSp n))
  | "rbit", [.x d sf, .x n _] => do one (.unary .rbit sf (← noSp d) (← noSp n))
  | "rev", [.x d sf, .x n _] => do one (.unary .rev sf (← noSp d) (← noSp n))
  | "rev64", [.x d true, .x n true] => do one (.unary .rev true (← noSp d) (← noSp n))
  | "rev16", [.x d sf, .x n _] => do one (.unary .rev16 sf (← noSp d) (← noSp n))
  | "rev32", [.x d true, .x n true] => do one (.unary .rev32 true (← noSp d) (← noSp n))
  | "prfm", [.name _, t] => do one (.prfm (← addrOf [t]))
  | "mrs", [.x d true, .name r] =>
      match r with
      | "nzcv" => one (.mrs d .nzcv) | "fpcr" => one (.mrs d .fpcr) | "fpsr" => one (.mrs d .fpsr) | "dit" | "s3_3_c4_c2_5" => one (.mrs d .dit)
      | _ => throw s!"system register {r}"
  | "msr", [.name r, .x n true] =>
      match r with
      | "nzcv" => one (.msr .nzcv n) | "fpcr" => one (.msr .fpcr n) | "fpsr" => one (.msr .fpsr n) | "dit" | "s3_3_c4_c2_5" => one (.msr .dit n)
      | _ => throw s!"system register {r}"
  | "msr", [.name "dit", .imm v] => one (.msrImm .dit v.toNat)
  | ".inst", [.imm 0xd503415f] => one (.msrImm .dit 1)      -- for assemblers that lack the names
  -- vectors
  | "movi", [.v d r, .imm v] => do one (.movi (r.bits == 128) d (← moviLane r v 0))
  | "movi", [.v d r, .imm v, .shift .lsl k] => do one (.movi (r.bits == 128) d (← moviLane r v k))
  | "movi", [.vs d 8, .imm v] => do one (.movi false d (← moviLane ⟨64, 1⟩ v 0))
  | "dup", [.v d r, .vel n e i] => do if e != r.esize then throw "dup" else one (.dupEl r d n i)
  -- scalar forms: the element into a b, h, s or d register, the rest of the register cleared
  | "dup", [.vs d b, .vel n e i] => do if 8 * b != e then throw "dup" else one (.dupEl ⟨e, 1⟩ d n i)
  | "mov", [.vs d b, .vel n e i] => do if 8 * b != e then throw "mov" else one (.dupEl ⟨e, 1⟩ d n i)
  | "dup", [.v d r, .x n sf] => do if sf != (r.esize == 64) then throw "dup" else one (.dupGen r d n)
  | "ins", [.vel d e di, .vel n e' ni] => do if e != e' then throw "ins" else one (.insEl e d di n ni)
  | "ins", [.vel d e di, .x n sf] => do if sf != (e == 64) then throw "ins" else one (.insGen e d di n)
  | "mov", [.vel d e di, .vel n e' ni] => do if e != e' then throw "mov" else one (.insEl e d di n ni)
  | "mov", [.vel d e di, .x n sf] => do if sf != (e == 64) then throw "mov" else one (.insGen e d di n)
  | "mov", [.x d true, .vel n 64 ni] => one (.umov 64 d n ni)
  | "mov", [.x d false, .vel n 32 ni] => one (.umov 32 d n ni)
  | "umov", [.x d sf, .vel n e ni] => do if sf != (e == 64) then throw "umov" else one (.umov e d n ni)
  | "mov", [.v d r, .v n r'] => do if r != r' || r.esize != 8 then throw "mov" else one (.v3 .orr r d n n)
  | "fmov", [.vs d 8, .x n true] => one (.fmovGen true d n)
  | "fmov", [.vs d 4, .x n false] => one (.fmovW true d n)
  | "fmov", [.x d false, .vs n 4] => one (.fmovW false d n)
  | "fmov", [.vs d 8, .vs n 8] => one (.vshift .shl false ⟨64, 1⟩ d n 0)
  | "shl", [.vs d 8, .vs n 8, .imm k] => do if k < 0 || 64 ≤ k then throw "shl" else one (.vshift .shl false ⟨64, 1⟩ d n k.toNat)
  | "sli", [.vs d 8, .vs n 8, .imm k] => do if k < 0 || 64 ≤ k then throw "sli" else one (.vshift .sli false ⟨64, 1⟩ d n k.toNat)
  | "ushr", [.vs d 8, .vs n 8, .imm k] => do if k < 1 || 64 < k then throw "ushr" else one (.vshift .ushr false ⟨64, 1⟩ d n k.toNat)
  | "sshr", [.vs d 8, .vs n 8, .imm k] => do if k < 1 || 64 < k then throw "sshr" else one (.vshift .sshr false ⟨64, 1⟩ d n k.toNat)
  | "fmov", [.x d true, .vs n 8] => one (.fmovGen false d n)
  | "ext", [.v d r, .v n r', .v m r'', .imm k] => do
      if r != r' || r != r'' || r.esize != 8 then throw "ext" else one (.vext (r.bits == 128) d n m k.toNat)
  | "tbl", [.v d r, .list ts r', .v m r''] => do
      if r != r'' || r'.esize != 8 || r'.count != 16 || r.esize != 8 then throw "tbl" else one (.tbl false (r.bits == 128) d ts m)
  | "tbx", [.v d r, .list ts r', .v m r''] => do
      if r != r'' || r'.esize != 8 || r'.count != 16 || r.esize != 8 then throw "tbx" else one (.tbl true (r.bits == 128) d ts m)
  | "ld1", [.list ts r, a] => do one (.ld1 r ts (← addrOf [a]))
  | "ld1", [.list ts r, a, .imm k] => do one (.ld1 r ts (← addrOf [a, .imm k]))
  | "st1", [.list ts r, a] => do one (.st1 r ts (← addrOf [a]))
  | "st1", [.list ts r, a, .imm k] => do one (.st1 r ts (← addrOf [a, .imm k]))
  | "ld1", .listEl t w i :: a => do one (.ld1El w t i (← addrOf a))
  | "st1", .listEl t w i :: a => do one (.st1El w t i (← addrOf a))
  | "ld2", .list ts@([_, _]) r :: a | "ld3", .list ts@([_, _, _]) r :: a => do
      one (.ldn r ts (← structAddr (ts.length * r.bits / 8) a))
  | "st2", .list ts@([_, _]) r :: a => do one (.stn r ts (← structAddr (ts.length * r.bits / 8) a))
  | "movi", [.v d r, .imm v, .msl k] => do one (.movi (r.bits == 128) d (← mslLane r v k))
  | "addhn", [.v d r, .v n r', .v m r''] => do
      if r' != ⟨2 * r.esize, r.count⟩ || r'' != r' then throw "arrangement" else one (.addhn r d n m)
  | "ld1r", [.list [t] r, a] => do one (.ld1r r t (← addrOf [a]))
  | "ld1r", [.list [t] r, a, .imm k] => do one (.ld1r r t (← addrOf [a, .imm k]))
  | "bic", [.v d r, .imm v] => do
      if !(r.esize == 16 || r.esize == 32) then throw "bic" else one (.vimm false (r.bits == 128) d (← moviLane r v 0))
  | "bic", [.v d r, .imm v, .shift .lsl k] => do
      if !(r.esize == 16 || r.esize == 32) then throw "bic" else one (.vimm false (r.bits == 128) d (← moviLane r v k))
  | "orr", [.v d r, .imm v] => do
      if !(r.esize == 16 || r.esize == 32) then throw "orr" else one (.vimm true (r.bits == 128) d (← moviLane r v 0))
  | "orr", [.v d r, .imm v, .shift .lsl k] => do
      if !(r.esize == 16 || r.esize == 32) then throw "orr" else one (.vimm true (r.bits == 128) d (← moviLane r v k))
  | "eor3", [.v d r, .v n r1, .v m r2, .v a r3] => do
      if ![r1, r2, r3].all (· == r) || r != ⟨8, 16⟩ then throw "eor3" else one (.sha3 .eor3 d n m a 0)
  | "bcax", [.v d r, .v n r1, .v m r2, .v a r3] => do
      if ![r1, r2, r3].all (· == r) || r != ⟨8, 16⟩ then throw "bcax" else one (.sha3 .bcax d n m a 0)
  | "xar", [.v d r, .v n r1, .v m r2, .imm k] => do
      if ![r1, r2].all (· == r) || r != ⟨64, 2⟩ || k < 0 || 64 ≤ k then throw "xar" else one (.sha3 .xar d n m 0 k.toNat)
  | "rax1", [.v d r, .v n r1, .v m r2] => do
      if ![r1, r2].all (· == r) || r != ⟨64, 2⟩ then throw "rax1" else one (.sha3 .rax1 d n m 0 0)
  | "sha512h", [.vs d 16, .vs n 16, .v m r] => do if r != ⟨64, 2⟩ then throw "sha512h" else one (.sha512 .h d n m)
  | "sha512h2", [.vs d 16, .vs n 16, .v m r] => do if r != ⟨64, 2⟩ then throw "sha512h2" else one (.sha512 .h2 d n m)
  | "sha512su0", [.v d r, .v n r1] => do if r1 != r || r != ⟨64, 2⟩ then throw "sha512su0" else one (.sha512 .su0 d n 0)
  | "sha512su1", [.v d r, .v n r1, .v m r2] => do
      if ![r1, r2].all (· == r) || r != ⟨64, 2⟩ then throw "sha512su1" else one (.sha512 .su1 d n m)
  | "cmeq", [.v d r, .v n r', .imm 0] => do if r != r' then throw "arrangement" else one (.vunary .cmeq0 false r d n)
  | "cmlt", [.v d r, .v n r', .imm 0] => do if r != r' then throw "arrangement" else one (.vunary .cmlt0 false r d n)
  | "cmge", [.v d r, .v n r', .imm 0] => do if r != r' then throw "arrangement" else one (.vunary .cmge0 false r d n)
  | "cmgt", [.v d r, .v n r', .imm 0] => do if r != r' then throw "arrangement" else one (.vunary .cmgt0 false r d n)
  | _, _ =>
    -- loads and stores
    if let some (bytes, signed) := loadNames.lookup mn then
      match ts with
      | .x t sf :: rest => do
          let b := if bytes == 0 then (if sf then 8 else 4) else bytes
          if signed && !sf && b == 4 then throw "ldrsw" else
          return rawOf (.ld b signed sf (← noSp t) (← addrOf rest))
      | .vs t b :: rest => do
          if bytes != 0 || signed then throw "load of a vector register" else
          return rawOf (.vldr b t (← addrOf rest))
      | _ => throw "load"
    if let some bytes := storeNames.lookup mn then
      match ts with
      | .x t sf :: rest => do
          let b := if bytes == 0 then (if sf then 8 else 4) else bytes
          return rawOf (.st b (← noSp t) (← addrOf rest))
      | .vs t b :: rest => do
          if bytes != 0 then throw "store of a vector register" else
          return rawOf (.vstr b t (← addrOf rest))
      | _ => throw "store"
    if mn == "ldpsw" then
      match ts with
      | .x t1 true :: .x t2 true :: rest => do
          let t1 ← noSp t1
          let t2 ← noSp t2
          return rawOf (.ldpsw t1 t2 (← addrOf rest))
      | _ => throw "ldpsw"
    if mn == "ldp" || mn == "stp" || mn == "ldnp" || mn == "stnp" then
      let ld := mn.startsWith "ld"
      match ts with
      | .x t1 sf :: .x t2 sf' :: rest => do
          if sf != sf' then throw "widths of a pair" else
          let b := if sf then 8 else 4
          let a ← addrOf rest
          if mn.endsWith "np" && !(a matches .off ..) then throw "ldnp" else
          let t1 ← noSp t1
          let t2 ← noSp t2
          return rawOf (if ld then .ldp b t1 t2 a else .stp b t1 t2 a)
      | .vs t1 b :: .vs t2 b' :: rest => do
          if b != b' then throw "widths of a pair" else
          let a ← addrOf rest
          return rawOf (if ld then .vldp b t1 t2 a else .vstp b t1 t2 a)
      | _ => throw "pair"
    -- arithmetic and logic with three operands
    if let some (sub, setf) := arithNames.lookup mn then
      match ts with
      | .x d sf :: .x n sf' :: rest => do
          if sf != sf' then throw "widths" else
          let useSp := d == 32 || n == 32
          if setf && d == 32 then throw "sp as the destination of a flag-setting form" else
          return rawOf (.addsub sub setf sf d n (← arithSrc sf useSp rest))
      | .v d r :: .v n r' :: [.v m r''] => do
          if r != r' || r != r'' then throw "arrangement" else
          if setf then throw "vector adds" else
          return rawOf (.v3 (if sub then .sub else .add) r d n m)
      | [.vs d 8, .vs n 8, .vs m 8] => if setf then throw "vector adds" else return rawOf (.v3 (if sub then .sub else .add) ⟨64, 1⟩ d n m)
      | _ => throw s!"{mn}"
    if mn == "adc" || mn == "adcs" || mn == "sbc" || mn == "sbcs" then
      match ts with
      | [.x d sf, .x n sf', .x m sf''] => do
          if sf != sf' || sf != sf'' then throw "widths" else
          return rawOf (.adcsbc (mn.startsWith "sbc") (mn.endsWith "s") sf (← noSp d) (← noSp n) (← noSp m))
      | _ => throw s!"{mn}"
    if let some (op, setf, inv) := logicNames.lookup mn then
      match ts with
      | .x d sf :: .x n sf' :: rest => do
          if sf != sf' then throw "widths" else
          let b ← logicSrc sf rest
          if d == 32 && (setf || !(b matches .imm _)) then throw "sp" else
          return rawOf (.logic op setf inv sf d (← noSp n) b)
      | _ => pure ()
    -- vector three-operand instructions
    let (base, upper) := upperOf mn
    match ts with
    | [.v d r, .v n r', .v m r''] =>
      if let some op := vLongNames.lookup base then
        -- r: destination; the sources have half-size elements (or the first is wide)
        if r'' != (if upper then ⟨r.esize / 2, 2 * r.count⟩ else ⟨r.esize / 2, r.count⟩) then throw "arrangement of a widening source" else
        if wideFirst op then (if r' != r then throw "arrangement" else pure ()) else
          (if r' != r'' then throw "arrangement" else pure ())
        return rawOf (.vlong op upper r d n m)
      if upper then throw s!"unknown instruction {mn}" else
      if let some op := vOp3.lookup mn then
        if r != r' || r != r'' then throw "arrangement" else
        return rawOf (.v3 op r d n m)
      throw s!"unknown instruction {mn}"
    | [.v d r, .v n r', .vel m e i] =>
      if let some op := vLongNames.lookup base then
        if r' != (if upper then ⟨r.esize / 2, 2 * r.count⟩ else ⟨r.esize / 2, r.count⟩) || e != r.esize / 2 then throw "arrangement" else
        return rawOf (.vlongEl op upper r d n m i)
      if let some op := vOp3.lookup mn then
        if r != r' || e != r.esize then throw "arrangement" else
        return rawOf (.v3el op r d n m i)
      throw s!"unknown instruction {mn}"
    | [.v d r, .v n r', .imm k] =>
      if let some op := vShiftNames.lookup base then
        let ok := match op with
          | .ushll | .sshll => r' == (if upper then ⟨r.esize / 2, 2 * r.count⟩ else ⟨r.esize / 2, r.count⟩)
          | .shrn | .rshrn => r' == ⟨2 * r.esize, if upper then r.count / 2 else r.count⟩
          | _ => r == r' && !upper
        if !ok || k < 0 then throw "arrangement" else
        return rawOf (.vshift op upper r d n k.toNat)
      throw s!"unknown instruction {mn}"
    | [.v d r, .v n r'] =>
      if base == "uxtl" || base == "sxtl" then
        if r' != (if upper then ⟨r.esize / 2, 2 * r.count⟩ else ⟨r.esize / 2, r.count⟩) then throw "arrangement" else
        return rawOf (.vshift (if base == "uxtl" then .ushll else .sshll) upper r d n 0)
      if let some op := vUnaryNames.lookup base then
        let ok := match op with
          | .xtn => r' == ⟨2 * r.esize, if upper then r.count / 2 else r.count⟩
          | .uaddlp | .uadalp => r' == ⟨r.esize / 2, 2 * r.count⟩
          | _ => r == r' && !upper
        if !ok then throw "arrangement" else
        return rawOf (.vunary op upper r d n)
      throw s!"unknown instruction {mn}"
    | [.vs d b, .v n r] =>
      if let some op := vAcrossNames.lookup mn then
        if 8 * b != (if op == .uaddlv then 2 * r.esize else r.esize) then throw "arrangement" else
        return rawOf (.across op r d n)
      throw s!"unknown instruction {mn}"
    | _ => throw s!"unknown instruction or operands: {mn}"

/-- One line: mnemonic and operands; `vl` is the vector length that the file states for SVE (0: none). -/
def parseRaw (line : Str) (vl : Nat := 0) : P RawInstr := do
  let s := Str.trim line
  let mn := Str.str (Str.lower (s.takeWhile (!·.isWhitespace)))
  let rest := Str.trim (s.dropWhile (!·.isWhitespace))
  let parts := if rest.isEmpty then [] else Str.splitTop rest ','
  -- FASTP_ADR xN, symbol or symbol+offset
  if mn == "fastp_adr" then
    if let [d, e] := parts then
      let (some sym, off) ← parseSymExpr (Str.trim e) | throw "FASTP_ADR: a symbol"
      if off < 0 || 2 ^ 32 ≤ off then throw "FASTP_ADR: offset" else
      match gpr (Str.str (Str.trim d)) with
      | some (.x n true) =>
        if 31 ≤ n then throw "FASTP_ADR: register" else
        return rawOf (.adr n) [{ op := .mem { sym := some (.code 0), disp := BitVec.ofInt 64 off }, name := some sym }]
      | _ => throw "FASTP_ADR: register"
  -- a post-index after a bracket is a separate operand; shift and extension operands follow a register
  let ts ← parts.mapM operand
  parseA64 (if mn == "fastp_adr" || mn == "FASTP_ADR".toLower then "fastp_adr" else mn) ts vl

end Isa.A64
