import Vrf.Core.Witness.RealRing
import Vrf.Core.Witness.RealTag
import Vrf.Core.Witness.RealNeeds
import Vrf.Core.Witness.RealBias
import Vrf.Core.Witness.Tags
/-! # A ring VRF, a tag and a committee in all games of their kind: the theorems -/
namespace Vrf.Core
open Common Table Designs
set_option exponentiation.threshold 800
theorem Designs.at_sizes {Q : Type} {R : Q → Type} {S : System Q R} [Fintype S.Out] [Nonempty S.Out] {M : S.Sim} {E : Env Q R}
    (H : ∀ q d h : ℕ, Secrecy M E q d h √(work q d h / Fintype.card Pad)) : Secrecy M E (2 ^ 64) (2 ^ 64) (2 ^ 64) (1 / 2 ^ 62) := by
  have e : √(work (2 ^ 64 : ℕ) (2 ^ 64 : ℕ) (2 ^ 64 : ℕ) / Fintype.card Pad) ≤ 1 / 2 ^ 62 := Real.sqrt_le_iff.2 ⟨by positivity,
    (div_le_div_of_nonneg_right (work_top (W := 2 ^ 132) (by positivity) (by positivity) (by norm_num)) (by positivity)).trans
      (by rw [Fintype.card_fin]; norm_num)⟩
  obtain ⟨a, b, c⟩ := H (2 ^ 64) (2 ^ 64) (2 ^ 64)
  exact ⟨fun A u => (a A u).trans e, fun A u => by linarith [b A u], fun m A u => by linarith [c m A u]⟩
theorem asconRingMeets : AsconRing := asconRing
theorem tableTagMeets : TableTag := by
  have c : clash (2 ^ 20) Pad Digest = 1 / 2 ^ 236 := groupSizes.2.1
  exact ⟨tag_gap, fun A => (tag_wrong A).trans c.le, fun A => ((tags (n := 1)).2.2.1 A).trans c.le,
    fun W ε A e hW hA => (tag_hits e hW hA).trans (le_of_eq (by norm_num)), tag_still, at_sizes tagHidden.2, tagHidden⟩
theorem sharedCommitteeMeets : SharedCommittee := by
  have n : Fintype.card (Fin (2 ^ 20) × Few 5 3) = 10 * 2 ^ 20 := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_finset_len, Fintype.card_fin]; norm_num [Nat.choose]
  have ne : Nonempty (Fin (Fintype.card (Fin (2 ^ 20) × Few 5 3))) := ⟨⟨0, by rw [n]; positivity⟩⟩
  have w (N : ℕ) (e : N = 10 * 2 ^ 20) : work (2 ^ 64) (2 ^ 64) (2 ^ 64 + (N + 1)) ≤ 2 ^ 132 :=
    work_top (by norm_num) (by rw [e]; norm_num) (by rw [e]; norm_num)
  refine ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ht => ⟨sharedSound, sharedRare ht, sharedHidden ht, sharedNeeds ht⟩,
    n, sharedSound, ?_, sharedRare (by omega),
    w _ n,
    ne, share_still, at_sizes (sharedHidden (by omega)).2⟩
  rw [clash, n, Fintype.card_fin, Fintype.card_fin]; norm_num
end Vrf.Core
