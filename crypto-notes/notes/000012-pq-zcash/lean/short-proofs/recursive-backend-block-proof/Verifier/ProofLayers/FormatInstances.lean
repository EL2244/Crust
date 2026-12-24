import Verifier.ProofLayers.LastLayerStep
import Verifier.ShapeClassTest
import TowerLayerCertificate
import RecursiveLayerCertificate
/-! The test clsB gives Cls; the final stage's step at two certified shapes, tower and recursive; the second reads its list in bundles. -/
namespace TerminalVerifier
open SampledLists SampledLists.TerminalLayers
theorem cls_of {s : TerminalLayers.Sh} {st : Bool} {a} (h0 : s.L ≤ 32 ∧ 1 ≤ s.b ∧ 80 ≤ s.L * s.D ∧ s.L * s.D ≤ 128 ∧ 2 ≤ s.D * s.j ∧ s.dz + s.sg ≤ 15 + s.s0 + 2 ^ 11 ∧ 0 < s.t ∧ s.zk = 0)
    (h : clsB [s.n, s.L, s.D, s.b, s.j, s.t, s.q, s.sg, s.tp, s.tg, s.tq, st.toNat] a = true) : Cls s st a := by
  obtain ⟨e, h1, h3, h4, h5, h6, h7, h8⟩ := of_decide_eq_true h
  simp only [List.cons.injEq, and_true] at e
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, ea, eb, ec⟩ := e
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h0
  have := KeccakLayerWeights.steps_ok h6 1 64 0 ((lpOf a).i "L" * (lpOf a).i "D")
  refine ⟨h1, e2.ge.trans a1, a2.trans e4.le, ⟨h3, ?_, a3, a4, a5, a6, a7, ?_, ?_, e1, e2, e3, e4, e5, e6, e7, a8, e8, e9, ea, eb⟩, (congrArg (TerminalLayers.Steps · _ _) h7).mp this, h8⟩
  · rw [lpOf, ← ec]; cases st <;> simp
  · rw [e6, e4, e3]; exact h5
  · rw [e5, e3]; exact h4
def sT : TerminalLayers.Sh := ⟨8388608, 450, 708, 23, 5, 15, 6, 348, 8, 0, 4, 6, 140737488355328, 31994531967617, 1297340296030, 1001836546 / 2 ^ 145, 1001836546 / 2 ^ 145, 548151711 / 2 ^ 142⟩
theorem sT_ok : sT.ok := by decide +kernel
theorem sT_closed : sT.Closed true := Sh.closed (l0 := 0) (l1 := 0) sT_ok TowerLast.row
theorem tower_cls {a} : clsB [8388608, 23, 5, 15, 6, 348, 8, 6, 140737488355328, 31994531967617, 1297340296030, 1] a = true → Cls sT true a := cls_of (s := sT) (st := true) (by decide)
/-- fin_step at the tower's shape sT, for lists of whole 32-byte words. The bound is Q (2^-132 + 3 / 2^256) + 2 Q^2 / 2^256. -/
theorem tower_step {H img} (A) {Q} : type_of% (fin_step sT_ok sT_closed (H := H) (img := img) sep32 A (Q := Q)) := fin_step sT_ok sT_closed sep32 A
def sR : TerminalLayers.Sh := ⟨16777216, 240, 395, 24, 5, 12, 4, 221, 7, 0, 4, 6, 140737488355328, 140737488355328, 850103371588, 1001836546 / 2 ^ 145, 1001836546 / 2 ^ 145, 1001836546 / 2 ^ 145⟩
theorem sR_ok : sR.ok := by decide +kernel
theorem sR_closed : sR.Closed true := Sh.closed (l0 := 0) (l1 := 0) sR_ok RecursiveLast.row
theorem recursive_cls {a} : clsB [16777216, 24, 5, 12, 4, 221, 7, 6, 140737488355328, 140737488355328, 850103371588, 1] a = true → Cls sR true a := cls_of (s := sR) (st := true) (by decide)
/-- fin_step at the cycle's shape sR, for the lists of bundles that sepBundles covers, with the same bound. -/
theorem recursive_step {H img} (A) {Q} : type_of% (fin_step sR_ok sR_closed (H := H) (img := img) sepBundles A (Q := Q)) := fin_step sR_ok sR_closed sepBundles A
end TerminalVerifier
#print axioms TerminalVerifier.recursive_step
#print axioms TerminalVerifier.tower_cls
#print axioms TerminalVerifier.tower_step
