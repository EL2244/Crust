import PrunedLedger.MemoScan
import PrunedLedger.Shares
import Ledger.ToyRuns
/-! Toy rings for the delivery theorem and the share bound -/
namespace PrunedLedger.ToySizeRuns
open M
instance (x w) : Decidable (RingOnly.V P H x w) := by unfold RingOnly.V; infer_instance
structure Cs where (avk lo hi : Nat) (its : List (Item Nat)) (σ : Nat) (fee : Option (FeeNote Nat))
def Cs.dc (c : Cs) : DCell Nat := ⟨c.its.map (·.d), c.its.map (·.β), c.σ + 1, 5, c.σ, 0, 9, c.fee⟩
def Cs.op (c : Cs) : Opening Nat := Run.opening P H ⟨c.avk, ⟨0, 0, 0, [], [], []⟩, c.lo, c.hi, []⟩ c.dc
def inp (K : Keys Nat) (v : Nat) : Item Nat :=
  let N : Note Nat := ⟨addr K 0, v, v + 1, v + 2⟩; ⟨.spend (K.full H 0 N) v, ⟨true, N, v⟩, K.β 0⟩
def outp (avk s θ : Nat) (N : Nat → Note Nat) : Item Nat :=
  let N := N (H .pad [5, s]); ⟨.out (H .ak [avk, s]) N.v θ (N.tri H).κ s, ⟨false, N, θ⟩, s⟩
/-- a form of two full cells -/
def twoCells (a b : Cs) (f : FeeNote Nat) (vb : Int) (memo : List Nat) : WForm :=
  let w := fun (p c : Cs) => ({ (default : Wit) with
    prev := p.op, γ := H .rng [c.σ + 1, c.lo, c.hi], ρ := 5, acts := c.its.map (·.act), eb := 9, κs := f.κ H, w := f.w, cap := f.cap } : Wit)
  { eff := ⟨4, vb, 0, [], memo, [a.op.desc H, b.op.desc H]⟩, ℓ := 0, e := 0, fee := 1
    pairs := (a.its ++ b.its).map (·.act.pair H 5 0), cms := Tri.cm H ⟨f.κ H, b.op.desc H, f.w - 1⟩, vw := [w b a, w a b], sw := [] }
def kem : Kem := ⟨fun c => (c + 1, c), fun k c => (k + c, mix c 1), fun d c => if d < c then some (mix (c - d - 1) 1) else none, fun _ => true⟩
def ra : Acct := ⟨11, 12⟩
def rb : Acct := ⟨21, 22⟩
def row : Row := ⟨0, 0, 2, 5, 6, 4, .Eo, 2, 2, [3]⟩
def yb : Pay := { rb.str H kem 3 262 with ξ := 31, v := 20, text := 77 }
def ya : Pay := { ra.str H kem 3 263 with ξ := 32, v := 10, own := true }
def fMemo : FeeNote Nat := ⟨ra.pk H 7, 41, 2, 2⟩
def c0 : Cs := ⟨11, 0, 2, [outp 11 1 51 (yb.note H 3), inp (ra.keys H) 40], 20, none⟩
def c1' : Cs := ⟨11, 0, 2, [outp 11 2 52 fun ψ => ⟨ra.pk H 7, 8, ψ, G H 11 [G H 15 [3, ra.xk H 3, 7, 8], ψ]⟩,
  outp 11 3 53 (ya.note H 3)], 0, some fMemo⟩
def memoFixture : List Nat := 3 :: ([41, 2, 7, 8].zipIdx.map fun x => x.1 ^^^ pad H 4 x.2 [3, ra.xk H 3, c1'.op.desc H]) ++
  yb.entry H kem ra 3 (cmOf H (yb.note H 3 (H .pad [5, 1]))) 0 ++ ya.entry H kem ra 3 (cmOf H (ya.note H 3 (H .pad [5, 3]))) 3
def YMemo := twoCells c0 c1' fMemo 0 memoFixture
def RMemo (memo : List Nat) : Run Nat := ⟨11, (twoCells c0 c1' fMemo 0 memo).eff, 0, 2, [c0.dc, c1'.dc]⟩
/-! A and B fund an output of 50 in A's cell (B pays 20); B holds the fee note and A pays 3 of vb = 5 -/
def o1 : Nat × Ents := (1, [(1, 20, 0)])
def o2 : Nat × Ents := (2, [])
def o3 : Nat × Ents := (3, [(0, 0, 3)])
def fShare : FeeNote Nat := ⟨6, H .shr (shArgs o3), 2, 2⟩
def big := outp A.avk 1 (H .shr (shArgs o1)) fun ψ => ⟨8, 50, ψ, 9⟩
def d0 : Cs := ⟨A.avk, 0, 1, [inp A 33, big], 0, none⟩
def d1 : Cs := ⟨B.avk, 1, 2, [inp B 30, outp B.avk 2 (H .shr (shArgs o2)) fun ψ => ⟨8, 6, ψ, 9⟩], 22, some fShare⟩
def YShare := twoCells d0 d1 fShare 5 []
def sA : Share := ⟨⟨A.avk, YShare.eff, 0, 1, [d0.dc]⟩, [o1, o3], [], some (d1.op, d1.dc.bArgs P H, fShare)⟩
def sB : Share := ⟨⟨B.avk, YShare.eff, 1, 2, [d1.dc]⟩, [o1, o2, o3], [⟨0, 1, d0.op, d0.dc.bArgs P H, big.d.N, big.d.θ⟩], none⟩
end PrunedLedger.ToySizeRuns
