import RecursiveNode.StampCheck
import RecursiveNode.HeadGates
/-! The node's check of a stamp. A bundle: f (the node's), u (evidence), (D, A) a cell. -/
namespace LedgerRules.RecursiveRows.RecursiveSoundness
open LedgerRules.ChainCircuits CompiledCircuits List
structure Bu where
  (f u : W4)
  cs : List (W4 × W4)
variable (o : Ops W4) (k : W4) (g : Rgy) (blk : Bool) (a : W4) (bs : List Bu) (ev : Bytes)
def Bu.v (b : Bu) : Safe.Call W4 := (1071, [b.u, b.f, (val o).n (.ofNat b.cs.length), kU (val o) k])
def Bu.lv (b : Bu) : List W4 := b.cs.flatMap fun x => [x.1, o.H 1050 [x.2, hc o (b.v o k)]]
/-- paid form: a bundle's leaves, then its word p -/
def wsU : List (List W4) := bs.flatMap fun b => [b.lv o k, [o.H 1051 [b.f, b.u]]]
def formU (ws : List (List W4)) : Bool := !bs.isEmpty && bs.all (!·.cs.isEmpty) && a != zero o && !ws.flatten.contains (zero o) && ws.flatten.Nodup &&
  (bs.flatMap fun b => b.f :: b.cs.flatMap fun x => [x.1, x.2]).Nodup && (bs.flatMap (·.cs)).length ≤ 4095 && ev.length == if blk then g.blk else g.pool
def paidU (Vf : Nat → Nat → Leaf.Dg → Bytes → Bool) : Bool := let ws := wsU o k bs; let h := if blk then g else StampCellCheck.as g 7
  formU o g blk a bs ev ws && Vf h.top (h.rk + 2) (digest o h true a [[(trE o ws).1]] ev) ev
/-- riding form, pool only: one bundle, id 11; Ver f u = its row verifies -/
def rideU (Ver : W4 → W4 → Bool) (Vf : Nat → Nat → Leaf.Dg → Bytes → Bool) (b : Bu) : Bool :=
  formU o g false a [b] ev [b.lv o k] && Ver b.f b.u && Vf 11 (g.rk - 1 + 2) (digest o (StampCellCheck.as g 11) true a [b.lv o k] ev) ev
def buOf (P : Par) (y : Body W4) (a u : W4) : Bu := ⟨itemS (val o) (y.spub o P 0), u, (range y.As.length).map fun j => ((y.vpub o P a j).D (val o), (y.spub o P j).A)⟩
/-- us = the words u read off the evidence -/
def busOf (P : Par) (p : Pack W4) (us : List W4) : List Bu := p.zipIdx.map fun y => buOf o P y.1.1 y.1.2.2 (us.getD y.2 (zero o))
end LedgerRules.RecursiveRows.RecursiveSoundness
