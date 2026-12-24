import CheckRun.Gadget
import Recursion.Merge
/-! Formats and shapes from exported files. -/
namespace CircuitFile
open TowerField RowChecker Leaf Recursion
def format (p : Array Nat) : Option Format := if p[0]! = 0 then none else some ⟨p[0]!, p[1]!, p[2]!, p[3]!⟩
def shape (p : Array Nat) : Prog.Sh := ⟨⟨p[0]!, p[1]!, p[2]!, p[3]! == 1, p[4]!, p[5]!, p[6]!, p[7]!, (chunks 4 (p.extract 15)).map fun l => ⟨l[0]!, l[1]!, l[2]!, l[3]!⟩⟩,
  if p[8]! = 0 then none else some ⟨p[8]!, p[9]!, p[10]!⟩, if p[12]! = 0 then none else some ⟨p[11]!, p[12]!, p[13]!, p[14]!⟩⟩
/-- the rows over words that were looked up, or whose whole row was -/
def covered (g : Glue) (R : Array RowChecker.Row) (find : RowChecker.Row → Nat) (used : Array Bool) : String :=
  let n := (tableK g).size
  let used := (R.extract n).foldl (fun u r => if used[find r]! then (split r).foldl (fun u q => u.setIfInBounds (find (normR q)) true) u else u) used
  coverage (R.extract 0 n) find used

def File.mark (f : File) : Marks := fun k => (f.marks.getD (3 * k) 0, f.marks.getD (3 * k + 1) 0, f.marks.getD (3 * k + 2) 0)
/-- The last marks are those of the fold's parts, the end, and the closing of each copy. chained says how the statement is hashed. -/
def mergeFile {h : Hashes} (g : ∀ [Ctx], Gadgets h) (chained : Bool) (f : File) : Except String String := do
  let p := f.params; let R := tableB f.g; let m := index R; let find := finder m; let c := 16 + 3 * p[15]!
  let n : Merge := ⟨p[0]!, p[1]!, p[2]!, p[3]!, (chunks 3 (p.extract 16 c)).toList.map fun x => (x[0]!, x[1]!, x[2]!),
    ⟨p[7]!, p[8]!, p[9]!, 0⟩, format (p.extract 11 15), shape (p.extract c), p[4]! == 1, p[5]! == 1⟩
  let words := 10 + n.acc; let parts := n.k * (2 + n.child.isSome.toNat) + if n.k > 1 then n.k else 0
  let (_, s) ← checkMerge g n ⟨f.o, f.zb, f.cap, f.g, f.fresh, find, f.mark, f.zb + 1, f.marks.size / 3 - 1 - 2 * parts,
    f.marks[f.marks.size - 2]! - ((words + 7) / 8 + if chained then 0 else (words - 1) / 128)⟩ R
  pure s!"{n.k} children, {f.rows} constraints, {covered f.g R find s.used}"
end CircuitFile
