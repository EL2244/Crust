import SignerRow.DeviceUnforgeability
/-! The device tries 2^(b + 7) nonces. An answer with b zero bits does not change at a larger count. -/
namespace TowerProofs.SqueezeOracle
open TowerProofs.CosetLeafHiding PT SlotPrograms CompiledCircuits.BlakeRowVerifier TowerField
theorem srch_more (h z b) : ∀ n m i, gr b ((srch z b n i).run h) → n ≤ m → (srch z b m i).run h = (srch z b n i).run h
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, _, e, _ => by simp only [srch, ask1, OP.bind, OP.run] at e ⊢; exact congrArg _ (if_pos e)
  | n + 1, m + 1, i, e, l => by
    simp only [srch, ask1, OP.bind, OP.run] at e ⊢; split; rfl
    exact srch_more h z b n m _ (by simpa only [if_neg ‹_›] using e) (by omega)
end TowerProofs.SqueezeOracle
