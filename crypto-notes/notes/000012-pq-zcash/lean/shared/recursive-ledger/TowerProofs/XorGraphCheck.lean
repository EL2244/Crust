import TowerProofs.NlVerifier
import CellCircuit.BlockGateTables
/-! The check behind Cx.HD: the XOR graphs give the forms of the NL definitions on every unit vector. M l n = the variables of node n as a bit mask (advice). -/
set_option synthInstance.maxSize 4000
namespace TowerProofs.ReferenceVerifier.NL
open BlockPlanes
variable (s : NL) (M : Nat → Nat → Nat) (z : Nat → BitVec 64) (U : Nat → Nat → Bool)
def steps : Nat → Array Step × List BlakeCompression.W
  | 0 => (#[], st z U 0)
  | n + 1 => let r := steps n; let h := stp z U n r.2; (r.1.push h, h.next)
def tabF (H : Array Step × List BlakeCompression.W) (l p : Nat) : ABC := let q := p / 16; let n := 2 * (7 - p % 8) + p % 16 / 8; let g := 4 * (q / 16) + 2 * (q % 2) + n / 8
  if q < 224 then (if q % 16 / 2 < 7 then gate z U (H.1.getD g ⟨[], [], 0, []⟩) g (q % 16 / 2) (4 * (n % 8) + l) else (false, false, false))
  else if q < 248 then chk z H.2 (q - 224) (4 * n + l) else (false, false, false)
def kth (t : ABC) (k : Nat) : Bool := if k = 0 then t.1 else if k = 1 then t.2.1 else t.2.2
def pl' (j b : Nat) : Nat × Nat := let a := 8 * ((j - 122) / 2) + b / 8; (a / 64 + 5 * (a / 16 % 4 + 4 * (a / 4 % 4 + 4 * (a % 4))), 8 * ((j - 122) % 2) + b % 8)
def nm (l c : Nat) : Nat := if 0 < c then M l (c - 1) else 0
def am (l k p : Nat) : Nat := nm M l (s.dg l k p) ^^^ (if l = 0 then nm M l (s.dg l 3 p) else 0) ^^^ if k = 2 then nm M l (s.dg l 4 p) else 0
def amA : Array Nat := (Array.range 49152).map fun i => s.am M (i / 12288) (i / 4096 % 3) (i % 4096)
def ky (l h : Nat) : Nat × List Nat := let m := fun l k z => (R 64).filter fun i => z < s.dg l k (64 * h + i); if m l 5 1 ≠ [] then (4, m l 5 1) else (3, m (l + 1) 3 0)
def on (l k p : Nat) : Bool := p / 64 < 62 ∧ (s.ky l (p / 64)).1 = k ∧ p % 64 ∈ (s.ky l (p / 64)).2
def dagOk : Bool := ((R 4).all fun l => ((R 10496).all fun n => M l n = 2 ^ n) && (((R (s.nd l).size).all fun i => ((s.nd l).getD i []).all (· ≤ 10496 + i) && M l (10496 + i) = ((s.nd l).getD i []).foldr (fun c x => nm M l c ^^^ x) 0) &&
    (R 5).all fun k => (R 4096).all fun p => s.dg l k p ≤ 10496 + (s.nd l).size)) && (R 3).all fun l => ((R 62).map (s.ky l)).eraseDups.Nodup && (R 4096).all fun p =>
    s.on l 4 p == decide (224 ≤ p / 16 ∧ p / 16 < 248 ∧ p / 16 ≠ 243 ∧ ¬ (p = PP 242 0 ∧ l = 0))
def unitW (A : Array Nat) (j b : Nat) : Bool := let y := (Array.range 200).map fun i => Rows.mk 64 fun c => pl' i c = pl' (122 + j) b; let z := (y.getD · 0); let H := steps z (fun _ _ => false) 56
  (R 4).all fun l => (R 4096).all fun p => let t := tabF z (fun _ _ => false) H l p; (R 3).all fun k => (A.getD (12288 * l + 4096 * k + p) 0).testBit (4096 + 64 * j + b) = kth t k
def unitU (A : Array Nat) (q : Nat) : Bool := let U := fun (_ : Nat) i => decide (i = q); let H := steps (fun _ => 0) U 56
  (R 3).all fun l => let o := s.on l 3 q; (R 4096).all fun p => let t := tabF (fun _ => 0) U H (l + 1) p; (R 3).all fun k => ((decide (q < 3584) && (A.getD (12288 * (l + 1) + 4096 * k + p) 0).testBit q) ^^ (decide (p = q) && o)) = kth t k
end TowerProofs.ReferenceVerifier.NL
