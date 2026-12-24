import CheckRun.CircuitFile
import CellSpec.SignatureGadget
/-! Parameters and signature checks from exported files. -/
namespace CircuitFile
open TowerField RowChecker Leaf
def par (kind alg depth id : Nat) (a : Array Nat) : Cell.Par := ⟨"test", kind, alg, depth, id, fun i => .ofNat 64 (a.getD i 0)⟩
/-- A lone signature check in the columns of Gd. Its first eight fresh words are the key and the message. -/
def gadget (f : File) : Cell.Gd :=
  let ix : Std.HashMap Nat Nat := f.fresh.zipIdx.foldl (fun m (c, i) => if c % 256 < 180 then m else m.insert c i) {}
  let ρ c := if c = f.o then 0 else match ix[c]? with
    | some i => if i < 8 then i + 1 else 2 ^ 24 + i - 8
    | none => if c % 256 < 188 then c - 256 * f.zb else c - 256 * f.zb + 256
  let isPublic (r : Row) := r.c.any fun e => f.o < e.1 && e.1 < f.o + 8
  ⟨f.params[0]!, f.params[1]!, f.fresh.size - 8, ⟨[], []⟩ :: (((tableK f.g).toList.filter fun r => !isPublic r && r ≠ ⟨[], []⟩).map fun r => normR (Cell.ren ρ r))⟩

end CircuitFile
