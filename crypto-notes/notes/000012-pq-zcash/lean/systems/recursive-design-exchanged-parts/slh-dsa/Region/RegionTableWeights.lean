import Region.RegionFileTest
import RecursiveGate.FastDecider
/-! The region's table against weights on selector, row lane, row, bit, word and block; the second value of an accumulator. -/
namespace RegionReader
open TowerField CompiledCircuits LedgerRules.BackendDecider RecursiveGate RecursiveVerifier.ProductDecider
variable (d : ByteArray)
/-- all nodes, each once; L = the nodes with leaves -/
@[specialize] def nds (L : Nat → F) (n : Nat) : Fs := n.fold (fun i _ v => let x := wn d (5 + i); let a := x / 2 ^ 31 % 2 ^ 31; let b := x % 2 ^ 31
  v.push (if 2 ^ 62 ≤ x then L i else if a < i ∧ b < i then v[a]! + v[b]! else 0)) #[]
/-- a table in parallel parts -/
def ptab (n : Nat) (f : Nat → F) : Array Fs := par (fun c => (Array.range 4096).map fun j => if j + 4096 * c < n then f (j + 4096 * c) else 0) (Array.range (n / 4096 + 1))
@[inline] def pget (t : Array Fs) (i : Nat) : F := t[i / 4096]![i % 4096]!
def fz (a b : F) : F := if b = 0 then 0 else fm a b
/-- the entries o + l of T at the bits l < n of m -/
def msk (T : Fs) (o : Nat) (m : U) (n : Nat) : F := n.fold (fun l _ s => if (m >>> l.toUInt64) &&& 1 = 1 then s + T[o + l]! else s) 0
variable (cf lr xt lc cw : Fs)
def valB : F := let T := (Array.range 4096).map fun i => fm lr[(i % 64 + i / 64) % 64]! lc[i % 64]!; let A := (Array.range 64).map fun o => msk T (64 * o) (-1) 64; let n := nn d
  let L := ptab n fun i => if wn d (5 + i) < 2 ^ 62 then 0 else nd d 0 (· + ·) (fun y m o => let u : U := ⟨m⟩; fm cw[y]! (if u = -1 then A[o % 64]! else msk T (64 * (o % 64)) u 64)) i
  let v := nds d (pget L) n; let r := ptab (nr d) fun r => fm xt[adr d r]! (LedgerRules.BackendDecider.sum 3 fun u => fz cf[u]! v[side d r u]!); LedgerRules.BackendDecider.sum (nr d) (pget r)
def val2 (ew eb : Fs) : F := let cw := (Array.range (256 * eb.size)).map fun y => fm eb[y / 256]! ew[y % 256]!
  valB d cf lr xt lc cw
/-- the table at the first n2 elements of A -/
def valZ (A : Fs) : F := let g := nw d; let x := fun a n => eqF (A.extract a (a + n)); val2 d (x (12 + g + s d + 8) 2) (x 0 6) (x 12 g) (x 6 6) (x (12 + g + s d) 8) (x (12 + g) (s d))
end RegionReader
