import Isa.Fetch
import Isa.Text
/-! `agree x86|a64 [VL]` reads lines of bytes (hexadecimal, in the order of memory), assembler text and the distance of its symbol from the following instruction, with tabs between.  It compares the micro-operation of what the decoder reads
with that of what the parser reads.  SVE text is read for any length or else for 128 bits, as the decoder does.  For adrp, which the linker completes, the distance is taken from the bytes.  Without text the bytes have to be read and to have a meaning. -/
open Isa Isa.Core

def bytes : List Char → List Byte
  | a :: b :: r => .ofNat 8 (16 * (digitVal a).getD 0 + (digitVal b).getD 0) :: bytes r
  | _ => []
def offset (i : Instr) : W := (i.ops.findSome? fun | .rel d => some d | .mem m => if m.rel then some m.disp else none | _ => none).getD 0
def place (d : W) : Operand → Operand
  | .label _ => .rel d
  | .mem m => if m.sym.isSome then .mem { m with sym := none, rel := true, disp := m.disp + d } else .mem m
  | o => o

/-- The table and the number of the row that reads the bytes. -/
def row (arm : Bool) (bs : List Byte) : Nat × Option Nat :=
  if arm then let w := bs[3]! ++ bs[2]! ++ bs[1]! ++ bs[0]!; (0, A64.Decode.rows.findIdx? fun r => w &&& r.mask == r.value && (r.read w).ok) else
  match X86.Dec.ehd bs, X86.Dec.vhd bs, X86.Dec.hd bs with
  | some h, _, _ => (2, X86.evexRows.findIdx? (·.is bs h))
  | _, some h, _ => (1, X86.vexRows.findIdx? (·.is bs h))
  | _, _, some h => (0, X86.legacyRows.findIdx? (·.is bs h))
  | _, _, _ => (0, none)

/-- Aliases, such as bic for and with the complement, are other expressions with the same values: these are compared on 16 states. -/
def alike (μ ν : Micro) : Bool := (List.range 16).all fun k =>
  let word (x : Nat) : W := .ofNat 64 ((x + 1) * (2 * k + 1) * 0x9e3779b97f4a7c15)
  let s : State := ⟨word, fun a => (word a.toNat >>> 56).setWidth 8, 0⟩
  match μ.step (fun _ => 0) 4 (fun _ => 0) s, ν.step (fun _ => 0) 4 (fun _ => 0) s with
  | some (a, e), some (b, e') => μ.acc.isNone && ν.acc.isNone && μ.undef == ν.undef && e == e' && a.rip == b.rip && (List.range Loc.count).all fun l => a.reg l == b.reg l
  | _, _ => false

def main (args : List String) : IO UInt32 := do
  let arm := args[0]! == "a64"
  let mut (all, unread, compared, bad) := (0, 0, 0, 0)
  let mut hit : Std.HashSet (Nat × Option Nat) := {}
  repeat
    let l := (← (← IO.getStdin).getLine).trimAscii.toString
    if l.isEmpty then break
    let f := l.splitOn "\t"; let bs := bytes f[0]!.toList; all := all + 1
    let x := if arm then (A64.decode (bs[3]! ++ bs[2]! ++ bs[1]! ++ bs[0]!)).map (·, 4) else X86.decode bs
    let some (y, μ) := (x.filter (·.2 == bs.length)).bind fun y => (sem (y.1.seenBy LeakRule.all)).map (y.1, ·) | unread := unread + 1; IO.println s!"UNREAD {l}"; continue
    let some t := f[1]? | continue
    let parsed (vl : Nat) : Option Micro := do
      let i ← (do (← if arm then A64.parseRaw t.toList vl else X86.parseRaw true t.toList).resolve fun _ => pure (Sym.code 0, 0)).toOption
      sem ({ i with ops := i.ops.map (place (if y.mn matches .a (.adrp _) then offset y else .ofNat 64 f[2]!.toNat!)) }.seenBy LeakRule.all)
    let some ν := parsed A64.anyVl <|> parsed 128 | IO.println s!"NOT PARSED {l}"; continue
    compared := compared + 1; hit := hit.insert (row arm bs)
    if μ != ν && !alike μ ν then bad := bad + 1; IO.println s!"DIFF {l}"
  let sizes := if arm then [A64.Decode.rows.length] else [X86.legacyRows.length, X86.vexRows.length, X86.evexRows.length]
  if compared > 0 then for (n, t) in sizes.zipIdx do for k in [0:n] do unless hit.contains (t, some k) do IO.println s!"ROW {t} {k}"
  IO.println s!"lines {all}, unread {unread}, compared {compared}, differ {bad}"
  return if bad == 0 then 0 else 1
