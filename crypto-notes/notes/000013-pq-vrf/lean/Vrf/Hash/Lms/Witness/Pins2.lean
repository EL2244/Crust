import Vrf.Hash.Lms.Proof.Digits
/-! # Pin: the checksum of the stock shape -/
namespace Vrf.Hash.Lms.Witness
/-- The first 32 digits are the bytes of the digest. The last two are the checksum of RFC 8554, high byte first, and it reads
every byte. -/
def Checksum : Prop := ∀ h hh b (y : Node), let d := (stock h hh b).digits y
  (∀ j : Fin 32, d (j.castLE (by decide : 32 ≤ 34)) = y j) ∧ 256 * (d 32 : ℕ) + (d 33 : ℕ) + ∑ j, (y j : ℕ) = 32 * 255
/-- The digest with bytes 0 to 31 has the checksum 8160 - 496 = 29 · 256 + 240. -/
def Rising : Prop := let d := (stock 20 (by decide)).digits fun j => j.castLE (by decide); d 32 = 29 ∧ d 33 = 240
theorem rising : Rising := by unfold Rising; decide +kernel
theorem summed : Checksum := fun _ _ _ y => by
  have : ∑ j, (y j : ℕ) ≤ 32 * 255 := by
    simpa using Finset.sum_le_card_nsmul .univ (fun j => (y j : ℕ)) 255 fun j _ => Nat.le_of_lt_succ (y j).2
  refine ⟨fun j => (digits_form ..).trans (dif_pos j.2), ?_⟩
  simp only [digits_form]
  show 256 * ((32 * 255 - ∑ j, (y j : ℕ)) / 256 ^ 1 % 256) + (32 * 255 - ∑ j, (y j : ℕ)) / 256 ^ 0 % 256 + _ = _
  omega
theorem checksum : Checksum ∧ Rising := ⟨summed, rising⟩
end Vrf.Hash.Lms.Witness
