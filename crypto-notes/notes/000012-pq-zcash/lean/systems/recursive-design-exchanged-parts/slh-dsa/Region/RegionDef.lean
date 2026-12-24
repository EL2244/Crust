import LedgerRules.ExpandedCircuit
/-! A region, read off the words that its digest hashes. Plain shape, one copy; columns y = word + 256 block. -/
namespace RegionReader
open TowerField CompiledCircuits List
variable (d : ByteArray)
def b0 : Nat := wd d 0
def b1 : Nat := wd d 0 + wd d 1
/-- nodes, bit rows, leaves; the number of words -/
def nn : Nat := wd d 2
def nr : Nat := wd d 3
def nl : Nat := wd d 4
def ox : Nat := 5 + nn d + 2 * nl d + 2 * nr d
def lg (n : Nat) : Nat := if n ≤ 1 then 0 else (n - 1).log2 + 1
/-- address bits of blocks -/
def s : Nat := max 6 (lg (b1 d))
def wk (i : Nat) : K := .ofNat 64 (wd d i)
/-- node of side k of row r; its address -/
def side (r k : Nat) : Nat := let o := 5 + nn d + 2 * nl d + 2 * r; if k = 0 then wd d o / 2 ^ 32 else if k = 1 then wd d o % 2 ^ 32 else wd d (o + 1) / 2 ^ 32
def rq (r : Nat) : Nat := wd d (5 + nn d + 2 * nl d + 2 * r + 1) % 2 ^ 32
def adr (r : Nat) : Nat := (b0 d + rq d r / 192) * 256 + rq d r % 192
section
variable {α : Type} (z : α) (ad : α → α → α)
def sum (n : Nat) (f : Nat → α) : α := (range n).foldl (fun a i => ad a (f i)) z
/-- a node; φ column mask rotation = a leaf -/
def nd (φ : Nat → K → Nat → α) (i : Nat) : α := let x := wd d (5 + i); let a := x / 2 ^ 31 % 2 ^ 31; let b := x % 2 ^ 31
  if 2 ^ 63 ≤ x then φ (x - 2 ^ 63) (.allOnes 64) 0 else if 2 ^ 62 ≤ x then sum z ad (b - a) fun j => let o := 5 + nn d + 2 * (a + j); φ (wd d o / 256) (wk d (o + 1)) (wd d o % 256)
  else if a < i ∧ b < i then ad (nd φ a) (nd φ b) else z
termination_by i
decreasing_by all_goals omega
end
variable (w : Nat → K)
def nv : Nat → K := nd d 0 (· ^^^ ·) fun y m o => (w y &&& m).rotateLeft o
/-- THE RELATION of the region: its bit rows -/
def Holds : Prop := ∀ r < nr d, nv d w (side d r 0) &&& nv d w (side d r 1) = nv d w (side d r 2)
end RegionReader
