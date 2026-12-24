import TowerBytes.TwoLaneImageTest
import TowerProofs.DisjointUnionConverse
/-! The union is disjoint: no pair of leaves that pass is refused by the rows of the slot. -/
namespace TowerProofs.ByteImages.FTwoLanes.Im
variable (I : Im)
def disj : Bool := let e := I.em; KeccakPrograms.Emb.disj e.1 e.2 I.K.P I.V.P I.S.P (KeccakPrograms.Emb.pmI I.K.P I.V.P I.S.P (r32 (sec I.m 16) 4))
theorem pair (h : I.disj = true) {B b c} (u : (I.leaf (0, b)).Runs (KeccakPrograms.ByteWires.onL B) true) (v : (I.leaf (1, c)).Runs (KeccakPrograms.ByteWires.onL B) true) :
    ∃ ln val, I.K.P.Sat ln (fun k => if k < 4 then KeccakPrograms.ByteWires.pub b k else KeccakPrograms.ByteWires.pub c (k - 4)) val ∧ ∀ i < I.K.P.ncall, B (KeccakPrograms.gate ln i) := by
  obtain ⟨_, _, s0, g0⟩ := KeccakPrograms.ByteWires.check_ok u; obtain ⟨_, _, s1, g1⟩ := KeccakPrograms.ByteWires.check_ok v
  obtain ⟨ln, val, s, g⟩ := KeccakPrograms.Emb.union h s0 s1
  have n : I.K.P.ncall = I.V.P.ncall + I.S.P.ncall := congrArg (·.getD 9 0) (of_decide_eq_true (Bool.and_eq_true_iff.1 h).2)
  exact ⟨ln, val, s, fun i l => by rw [g i l]; split; exacts [g0 _ ‹_›, g1 _ (show _ < I.S.P.ncall by omega)]⟩
#print axioms pair
end TowerProofs.ByteImages.FTwoLanes.Im
