import Isa.Reloc
import Std.Data.HashMap
/-! # Finding where a program lies in a larger one (not trusted) -/
namespace Isa
open Core X86

def dataSyms (i : Instr) : List Nat :=
  i.ops.filterMap fun
    | .mem { sym := some (.data j), .. } | .label (.data j) => some j
    | _ => none

/-- By the names of the labels, and for data by the instructions that refer to it. -/
def findReloc (p P : Program) : Except String Reloc := do
  let big : Std.HashMap String (List Nat) := P.labels.foldl (fun m l => m.insert l.1 (l.2 :: m.getD l.1 [])) {}
  let mut segs : List (Nat × Nat) := []
  for (n, i) in p.labels.toArray.qsort (fun a b => a.2 < b.2) do
    let cands := big.getD n []
    if !segs.isEmpty && cands.contains (shiftBy segs i) then continue
    if n.contains ':' then continue
    let some j := cands.getLast? | throw s!"label {n} is missing in the larger program"
    segs := (i, j) :: segs
  let ends := segs.filterMap fun s => if s.1 == 0 then none else some (s.1 - 1)
  let back := ((segs.map fun s => (s.2, s.1)).toArray.qsort fun a b => a.1 > b.1).toList
  let code := P.code.toArray
  let mut m : Std.HashMap Nat Nat := {}
  for (ins, i) in p.code.zipIdx do
    for (a, b) in (dataSyms ins).zip (dataSyms (code.getD (shiftBy segs i) default)) do m := m.insert a b
  let mut data : List Nat := []
  for (d, j) in p.data.zipIdx do
    match m[j]? with
    | some k => data := data ++ [k]
    | none =>
      let used := data ++ m.values
      let some (_, k) := P.data.zipIdx.find? fun (e, k) => e == d && !used.contains k | throw s!"data block {j} is missing"
      data := data ++ [k]
  return ⟨segs, back, data, ends, P.data.length⟩

end Isa
