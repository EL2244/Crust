import Vrf.Ring.Cipher.Proof.Hides
import Vrf.Ring.Cipher.Proof.Code
import Vrf.Ring.Witness.Code
/-! # Zero knowledge in the suite Aes: top theorems -/
namespace Vrf.Ring.Top
theorem aesHides : AesHides := Ring.aesHides
theorem codeCounts : CodeCounts := Code.Counting.codeCounts
theorem codeHideFigure : CodeHideFigure := Code.Counting.figure
theorem codeAesHides : CodeAesHides := fun X M _ W₀ => by
  have one {a b : ENNReal} (ha : a ≤ 1) (hb : b ≤ 1) : |a.toReal - b.toReal| ≤ 1 := by
    have := ENNReal.toReal_le_of_le_ofReal zero_le_one (ha.trans_eq ENNReal.ofReal_one.symm)
    have := ENNReal.toReal_le_of_le_ofReal zero_le_one (hb.trans_eq ENNReal.ofReal_one.symm)
    exact abs_le.2 ⟨by linarith [a.toReal_nonneg], by linarith [b.toReal_nonneg]⟩
  have k : (Fintype.card (BitVec 108) : ℝ) = 2 ^ 108 := by rw [Code.Counting.card_bv]; norm_num
  have all (s u) := k ▸ aesHides (Code.salted s) (Code.saltedLanes s) X M W₀ u _ _ 3 Code.small.exact Code.small.basis rfl (codeCounts s X M)
  refine ⟨fun u G RG E B q d h n hE hB => ?_, fun u G RG E B q d h n hE hB => ?_⟩ <;> dsimp only <;> split
  exacts [(all _ u G RG E B q d h n hE hB).trans ((codeHideFigure X M _ (sq_nonneg _)).2.1 n ‹_›), one (PMF.coe_le_one ..) (PMF.coe_le_one ..),
    (all _ u G RG E B q d h n hE hB).trans ((codeHideFigure X M _ (sq_nonneg _)).2.2 n ‹_›), one (PMF.coe_le_one ..) (PMF.coe_le_one ..)]
end Vrf.Ring.Top
