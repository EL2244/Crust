import TxidTree.TypedPathExamples
import TxidTree.TypedPathLinkExamples
/-! path_any at the page's depths (14 and 32), and the deletion of the tie between the typed path and the birth epoch. -/
namespace LedgerRules.ChainCircuits.TxidNoteTree.TreeTraces
open Safe
set_option maxRecDepth 100000
def pR : NP Term := { pN with p3 := pathOf o DomainTagNumber.nd 14 ((cN.getD 1 []).map (Mem.word o P)) 1 ++ pathOf o DomainTagNumber.nd 32 (cN.map (blkR o P 14)) 1 }
theorem path_at : pR.okB o 46 nfw (rtB o P 14 32 cN) = true ∧ ∃ b, cN[ofBits ((pR.p3.drop 14).map (·.1))]? = some b ∧ nfw ∈ b.flatMap (Mem.leaves o) :=
  ⟨by decide +kernel, path_any (P := P) (dH := 32) (D := (7, [n 1]) :: (nodeCalls o P 14 32 cN ++ pR.callsB o nfw)) (by decide) (by decide) (nc _)
    (fun _ m => .tail _ (List.mem_append_left _ m)) (.head _) (fun _ m => .tail _ (List.mem_append_right _ m)) (by decide +kernel)⟩
-- without the test that the word is among the four, any word climbs to rt
example : ({ pR with q := pN.q } : NP Term).okB o 46 (o.H 7 [n 2]) (rtB o P 14 32 cN) = false ∧
    (val o).climb DomainTagNumber.nd (pR.M o (o.H 7 [n 2])) pR.p3 = rtB o P 14 32 cN ∧ o.H 7 [n 2] ∉ cN.flatten.flatMap (Mem.leaves o) := by decide +kernel
end LedgerRules.ChainCircuits.TxidNoteTree.TreeTraces
namespace LedgerRules.Safe.Demo
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.TxidNoteTree List
set_option maxRecDepth 100000
/-- cellOk with the birth epoch read from free bits -/
def cellFree (y : Body Nat × Nat × Nat) (k : Nat) (c : CW Nat) : Bool := let x := y.1.vpub o1 P1 y.2.2 k
  (unlift o1 P1 y.2.2 c.ls).any (fun a => P1.ok (Vt o1 P1 H1 { x with anc := a } c.v0)) && c.v0.shape P1 H1 && pathT o1 P1 2 1 1 x c && P1.ok (S (val o1) P1 box (y.1.spub o1 P1 k) c.s)
/-- the output spent at height 12 is spent again nine blocks on, by a witness that names the newest block as its birth -/
def respend (ok : Body Nat × Nat × Nat → Nat → CW Nat → Bool) : Bool := Option.isSome do
  let s ← storyT; let p := s.2.2.2; let ch := replicate 9 ([], []) ++ ch0
  let an ← (← runT ch).1.getLast?; let tb := paths (bsOf o1 ch)
  let ws ← p.wits o1 P1 (nks kitL 1) an (fun _ => some (replicate P1.dI (false, 0) ++ pathOf o1 DomainTagNumber.nd P1.dH (replicate ch.length 0) (ch.length - 1))) (H1.build o1 (viewsT o1 P1 2 ch)) []
  let y := (p.body o1 P1 H1 (P1.x an.n) 0 ws, an.n, an.word o1 P1)
  guard ((runT (([[y]], []) :: ch)).isSome && ws.zipIdx.all fun ((v, s), k) => ok y k ⟨[], v, v.pos.map fun q => (q, if q.sp then (tb.lookup (q.cm (val o1) P1 v.rho)).getD np0 else np0), s⟩)
theorem del_birth : respend cellFree = true ∧ respend (cellOk o1 P1 H1 box 2 1 1) = false := by decide +kernel
end LedgerRules.Safe.Demo
#print axioms LedgerRules.ChainCircuits.TxidNoteTree.TreeTraces.path_at
#print axioms LedgerRules.Safe.Demo.del_birth
