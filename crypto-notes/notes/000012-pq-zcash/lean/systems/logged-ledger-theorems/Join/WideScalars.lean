import Join.GroupPairScalars
import Join.WideSlotOverFour
/-! Cells of the lists group and pair: cellP followed by WideNodeRig.cel is injective below 2240. -/
namespace LoggedLedger
theorem cellW_inj {a b} (x : a < 2240) (y : b < 2240) (e : WideNodeRig.cel (cellP a) = WideNodeRig.cel (cellP b)) : a = b := by
  have k : ∀ a < 2240, (cellP a).1 < 64 ∧ (cellP a).2 < 35 := fun a _ => by unfold cellP; split_ifs <;> dsimp only <;> omega
  replace e := WideNodeRig.cel_inj (k a x) (k b y) e
  unfold cellP at e; split_ifs at e <;> simp only [Prod.ext_iff] at e <;> omega
end LoggedLedger
