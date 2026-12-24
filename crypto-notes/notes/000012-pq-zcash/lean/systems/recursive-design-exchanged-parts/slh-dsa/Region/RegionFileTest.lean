import Region.RegionDef
/-! The test on a region file: sizes, columns inside the region, one row a place. -/
namespace RegionReader
open TowerField CompiledCircuits List
variable (d : ByteArray)
/-- row bits and variables of the table M2 -/
def nw : Nat := 8 + s d
def n2 : Nat := 22 + nw d + s d
def lfs (i : Nat) : List (Nat × K × Nat) := let x := wd d (5 + i); let a := x / 2 ^ 31 % 2 ^ 31; let b := x % 2 ^ 31
  if 2 ^ 63 ≤ x then [(x - 2 ^ 63, .allOnes 64, 0)] else if 2 ^ 62 ≤ x then (range (b - a)).map fun j => let o := 5 + nn d + 2 * (a + j); (wd d o / 256, wk d (o + 1), wd d o % 256) else []
def inR (y : Nat) : Bool := b0 d ≤ y / 256 && y / 256 < b1 d
def wf : Bool := (d.size = 8 * ox d ∧ wd d 1 ≤ 2 ^ 20 ∧ 0 < b0 d ∧ b1 d ≤ 2 ^ s d) &&
  ((nn d).all fun i _ => wd d (5 + i) % 2 ^ 31 ≤ d.size && (lfs d i).all fun t => inR d t.1 && t.2.2 < 64) &&
  (let v := (nr d).fold (fun r _ v => v.set! (rq d r) r) (Array.replicate (192 * wd d 1) 0); (nr d).all fun r _ => (side d r 0 < nn d ∧ side d r 1 < nn d ∧ side d r 2 < nn d) ∧ rq d r < 192 * wd d 1 ∧ v[rq d r]! = r)
end RegionReader
