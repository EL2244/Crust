import Isa.X86.Decode
import Isa.Include
import Isa.Sem
/-! # The decoder reads encodings as the parser reads their text -/
namespace SailX86
open Isa Isa.Core Isa.X86

/-- The same instruction, but for the distance in a jump or in an address relative to the next instruction, which the text names by a symbol. -/
def blur (i : Instr) : Instr :=
  { i with forPublic := false, evex := false, vex := false, ops := i.ops.map fun
      | .label _ | .rel _ => .rel 0
      | .mem m => if m.rel || m.sym.isSome then .mem { m with rel := true, sym := none, disp := 0 } else .mem m
      | o => o }
def reads (r : List (BitVec 8) × Instr) : Bool := (Instr.effect r.2).isSome && (decode r.1).any fun d => d.2 == r.1.length && blur d.1 == blur r.2

/-- For each row an encoding that it reads, as an instruction with a meaning -/
def hits {ρ η : Type} (hd : Dec.Bytes → Option η) (is : ρ → Dec.Bytes → η → Bool) (ins : ρ → Dec.Bytes → η → Instr) (rows : List ρ) (l : List Dec.Bytes) : Bool :=
  l.length == rows.length && (rows.zip l).all fun x => (hd x.2).any fun h => is x.1 x.2 h && (ins x.1 x.2 h).effect.isSome

open Lean Meta Elab Command in
/-- encodings n "file": each line has bytes in hexadecimal and their text (T a label, D a datum).  Defines n, and n.legacy, n.vex, n.evex with an encoding for each row; a line that the decoder does not read so is an error. -/
elab "encodings " n:ident file:str : command => liftTermElabM do
  let mut out := #[]
  let mut bad := #[]
  for l in (← Isa.readSource file.getString).splitOn "\n" do
    let h :: r := l.splitOn " " | continue
    if r.isEmpty then continue
    let bs := (chunks 2 h.toList).map fun c => BitVec.ofNat 8 ((digits 16 c).getD 0)
    match (do (← parseRaw true (" ".intercalate r).toList).resolve fun s => pure (if s == "D" then .data 0 else .code 0, 0) : P Instr) with
    | .ok x => if reads (bs, x) then out := out.push (bs, x) else bad := bad.push l
    | .error e => bad := bad.push (l ++ ": " ++ e)
  let v := toExpr out.toList
  addDecl <| .defnDecl { name := (← getCurrNamespace) ++ n.getId, levelParams := [], type := ← inferType v, value := v, hints := .abbrev, safety := .safe }
  let pick {ρ η : Type} (nm : Name) (hd : Dec.Bytes → Option η) (is : ρ → Dec.Bytes → η → Bool) (ins : ρ → Dec.Bytes → η → Instr) (rows : List ρ) : TermElabM Unit := do
    let l := rows.map fun r => out.find? fun x => hits hd is ins [r] [x.1]
    let v := toExpr (l.filterMap (·.map (·.1)))
    addDecl <| .defnDecl { name := (← getCurrNamespace) ++ n.getId ++ nm, levelParams := [], type := ← inferType v, value := v, hints := .abbrev, safety := .safe }
    unless l.all (·.isSome) do logError m!"{nm}: no encoding for the rows {l.zipIdx.filterMap fun x => if x.1.isNone then some x.2 else none}"
  pick `legacy Dec.hd Dec.HRow.is Dec.HRow.ins legacyRows
  pick `vex Dec.vhd Dec.VRow.is Dec.VRow.ins vexRows
  pick `evex Dec.ehd Dec.ERow.is Dec.ERow.ins evexRows
  unless bad.isEmpty do logError m!"not read: {bad.size} lines\n{"\n".intercalate bad.toList}"

end SailX86
