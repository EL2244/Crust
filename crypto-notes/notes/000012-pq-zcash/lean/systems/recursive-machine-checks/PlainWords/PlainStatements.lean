import TowerChecks.PlainStatements
import LedgerRules.SigWordsLayout
import RecursiveNode.Keys
import LedgerRules.RecursiveNodeFrame
/-! The recursive design in plain words: picks of V, S with any t, lifts, the words of a stamp, the node's check. V and the history reads are imported from TowerChecks.PlainStatements. Definitions only. -/
namespace PlainRecursion
open LedgerRules.ChainCircuits Kit
abbrev Call := Nat × List W4
def hv (c : Call) : W4 := H c.1 c.2
/-- no two calls of D share a value, and none gives 0 -/
def Clean (D : List Call) : Prop := (∀ a ∈ D, ∀ b ∈ D, hv a = hv b → a = b) ∧ ∀ a ∈ D, hv a ≠ .z
def climbC (t : Nat) : W4 → List (Bool × W4) → List Call
  | _, [] => []
  | x, s :: p => let c := (t, if s.1 then [s.2, x] else [x, s.2]); c :: climbC t (hv c) p
/-- V in full = VOut and this: eight ports, then a row of pick bits a position -/
structure Picks (x : VPub W4 U Bool) (w : VWit W4 U Bool) : Prop where
  shape : (∀ p ∈ w.pos, p.row.shape = (0, 0, 0, 0)) ∧ w.hist.map Row.shape = .replicate 8 (1, 1, 1, 0) ++ .replicate 4 (0, 0, 8, 0)
  pick : ∀ q ∈ (qs x w).zip (w.hist.drop 8), (q.1.1 → q.1.2.sp → birth q.1.2 < w.e → ∃ j < 8, q.2.bs.getD j false) ∧
    ∀ j < 8, q.2.bs.getD j false → ∃ lo ≤ birth q.1.2, port w j = (true, kaB 1 chid (mk q.1.2), lo)
/-! The signature clause: max(t, 1) members (key, token key, path) at distinct places, in any order; policy and paths are calls of D. -/
def SgnChain (sg : List (WordSigSet.Sig TowerField.K)) (k m : W4) : Bool := sg.any (WordSigSet.verify CompiledCircuits.realC (.of CompiledCircuits.realC (encW chid) WordSigSet.std) (encW k) (encW m))
structure SAny (D : List Call) (sg : W4 → W4 → Bool) (x : SPub W4 U) (w : SWit W4 U Bool) : Prop where
  S1 : w.blinds.length = 4 ∧ x.A = H 16 [H 13 (w.al :: w.blinds.map fun b => H 1 [w.au, b]), w.rest]
  S2 : w.lo ≤ x.k ∧ x.k < w.hi
  S3 : ∃ t rt h, ∃ ms : List (W4 × W4 × List (Bool × W4)), w.au = H 192 [⟨t, 1, 4, 0⟩, rt, h] ∧ (192, [⟨t, 1, 4, 0⟩, rt, h]) ∈ D ∧ ms ≠ [] ∧ t.toNat ≤ ms.length ∧ (ms.map fun m => bits (m.2.2.map (·.1))).Nodup ∧
    ∀ m ∈ ms, m.2.2.length = 4 ∧ climb 193 (H 194 [m.1, m.2.1]) m.2.2 = rt ∧ sg m.1 (H 20 [x.m, ⟨w.lo, w.hi, 0, 0⟩]) ∧ (194, [m.1, m.2.1]) :: climbC 193 (H 194 [m.1, m.2.1]) m.2.2 ⊆ D
/-- rows of L lead from anchor a down to anchor b -/
inductive Lifted (L : List (LWit W4 U Bool)) : W4 → W4 → Prop
  | same {a} : Lifted L a a
  | step {b l} : l ∈ L → l.path.length = 14 → climb 19 l.low l.path = l.sp → Lifted L l.low b → Lifted L (H 17 [num l.e, l.rt, l.hr, l.sp]) b
/-! The words of a stamp. Each function gives a value and the calls that it makes. -/
abbrev Cell := VPub W4 U Bool × SPub W4 U
def dC (x : VPub W4 U Bool) : Call := (25, ⟨bits (x.first :: x.last :: x.hasU :: x.g.map (·.1)), 0, x.vbal, x.fee⟩ :: x.Ap :: x.A :: x.u :: x.cmF :: num x.x :: x.g.flatMap fun g => [g.2.1, g.2.2])
def fC (y : SPub W4 U) : Call := (26, [y.A, y.m, num y.k, y.Ap])
/-- D_0, f_0, D_1, .. -/
def opens (b : List Cell) : List Call := b.flatMap fun c => [dC c.1, fC c.2]
def pairs : List W4 → List W4 × List Call
  | a :: b :: r => (H 1031 [a, b] :: (pairs r).1, (1031, [a, b]) :: (pairs r).2)
  | l => (l, [])
def join : Nat → List W4 → W4 × List Call
  | n + 1, a :: b :: r => let y := pairs (a :: b :: r); ((join n y.1).1, y.2 ++ (join n y.1).2)
  | _, l => (l.headD .z, [])
def word (b : List Cell) : W4 × List Call := join (opens b).length ((opens b).map hv)
def chain : W4 → List W4 → W4 × List Call
  | y, [] => (y, [])
  | y, x :: r => ((chain (H 1034 [y, x]) r).1, (1034, [y, x]) :: (chain (H 1034 [y, x]) r).2)
def top : List W4 → W4 × List Call
  | [x] => (x, [])
  | l => chain .z l
/-- the root of the bundles s under the anchor a -/
def stamp (s : List (List Cell)) (a : W4) : W4 × List Call := let y := top (s.map fun b => (word b).1); (H 27 [y.1, a], (27, [y.1, a]) :: y.2 ++ s.flatMap fun b => (word b).2 ++ opens b)
/-! From a body to its cells; the check of a stamp in a block. coin = id, till = expiry, x = epoch. -/
def root (t : Nat) : Nat → List W4 → W4
  | _, [] => .z
  | 0, x :: _ => x
  | d + 1, l => H t [root t d (l.take (2 ^ d)), root t d (l.drop (2 ^ d))]
def tree (t : Nat) (l : List W4) : W4 := root t (2 * l.length - 1).log2 l
def txid (b : Hd W4) : W4 := H 21 [⟨b.n, b.vbal, b.branch, b.till⟩, ⟨.ofNat b.As.length, .ofNat b.memo.length, 0, 0⟩, numW b.coin, b.lane, tree 38 ((chunks 8 ((b.memo.length + 7) / 8) b.memo).map (H 22)), tree 37 b.As]
def cells (a : W4) (b : Body W4) : List Cell := (List.range b.As.length).map fun j =>
  let last := j + 1 == b.As.length; let A := b.As.getD j .z; let Ap := b.As.getD ((if j = 0 then b.As.length else j) - 1) .z
  ({ anc := a, first := j == 0, last, hasU := b.coin != 0, u := if b.coin = 0 then .z else H 23 [numW b.coin], A, Ap, x := b.x
     g := (List.range 4).map fun i => match b.pairs[j * 4 + i]? with | some g => (true, g) | none => (false, .z, .z)
     vbal := if j = 0 then b.vbal else 0, fee := if last then b.fee else 0, cmF := if last then b.cmF else .z }, ⟨A, .ofNat j, txid b.toHd, Ap⟩)
/-- id 65, rank 3, key, root, then 165 words of the evidence -/
def head (key r : W4) (ev : List UInt8) (i : Nat) : TowerField.K := (65 :: 3 :: (encW key).l ++ (encW r).l).getD i (.ofNat 64 (CompiledCircuits.wd ⟨ev.toArray⟩ (i - 10)))
/-- keyed BLAKE3 of 175 words -/
def dig (m : Nat → TowerField.K) : Leaf.Dg := CompiledCircuits.FrameRows.kh (CompiledCircuits.FrameRows.fV CompiledCircuits.realC) 0 175 m CompiledCircuits.FrameRows.kA
/-- Vf = the proof verifier with its decider, on (id, rank, digest, bytes) -/
def Check (key : W4) (Vf : Nat → Nat → Leaf.Dg → List UInt8 → Bool) (p : Pack W4) (ev : List UInt8) : Prop := ∃ a, a ≠ .z ∧ p ≠ [] ∧ p.length ≤ 4095 ∧ (∀ y ∈ p, y.2.2 = a ∧ y.1.As ≠ []) ∧
  let s := p.map fun y => cells a y.1; let ws := (s.flatMap opens).map hv; ws.Nodup ∧ .z ∉ ws ∧ ev.length = 59840 ∧ Vf 65 3 (dig (head key (stamp s a).1 ev)) ev
end PlainRecursion
