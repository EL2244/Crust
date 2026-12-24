import SecretSBoxes.Cipher.Key.Recover
import SecretSBoxes.Cipher.Key.Samples

/-!
# With enough data, linear algebra finds a key

The link through a middle S-box turns each collision in a column or a diagonal into a linear equation for an outer layer.
One circuit (`key_from_rich`) solves these equations and reads off the middle layer, whenever the known encryptions are
rich. The whole codebook is rich, and so are `N ^ ρ` random samples for `ρ > (K + 1)/2`.
-/

set_option synthInstance.maxSize 4096
namespace SecretSBoxes
open Complexity Filter Cipher

/-- **Lemma 9.11, first claim.** -/
theorem codebook_reveals_a_key : CodebookRevealsAKey := by
  intro K hK
  obtain ⟨s, _, recover⟩ := key_from_rich hK
  obtain ⟨c, total⟩ : PolyInN fun w => s w + Fintype.card (Pair K w) * (2 * len (Block K w)) := by poly_in_N
  refine ⟨c, (eventually_ge_atTop 1).mono fun w hw Λ admissible => ?_⟩
  obtain ⟨A, size, correct⟩ := recover w Λ admissible
  have pairs := HasCirc.pi_const fun p : Pair K w =>
    (Decides.eq (wires fun E : Block K w → Block K w => E p.1) (wires fun _ => p.2)).hasCirc
  simp only [Nat.zero_add] at pairs
  exact ⟨_, (size.comp pairs).mono (total w hw), fun S => correct S _ (fun _ => id) (codebook_rich Λ S)⟩

/-- **Section 4.2.** -/
theorem many_plaintexts_reveal_a_key : ManyPlaintextsRevealAKey := by
  intro K ρ hK many
  obtain ⟨s, _, recover⟩ := key_from_rich (Nat.le_of_succ_le hK)
  obtain ⟨c, total⟩ : PolyInN fun w =>
      s w + Fintype.card (Pair K w) * (⌊(N w : ℝ) ^ ρ⌋₊ * (2 * len (Pair K w) + 2) + 1) := by
    have := PolyInN.floor_rpow ρ
    poly_in_N
  refine ⟨c, ?_⟩
  filter_upwards [samples_rich hK many, eventually_ge_atTop 1] with w rich hw Λ admissible
  obtain ⟨A, size, correct⟩ := recover w Λ admissible
  have pairs := HasCirc.pi_const fun p : Pair K w => (Decides.any fun n =>
    Decides.eq (wires fun data : Data K w ⌊(N w : ℝ) ^ ρ⌋₊ => data n) (wires fun _ => p)).hasCirc
  simp only [Nat.zero_add, Fintype.card_fin] at pairs
  refine ⟨_, (size.comp pairs).mono (total w hw), fun S => (rich Λ S admissible).trans ?_⟩
  rw [success, pr_samples, pr_samples]
  exact Law.pr_mono _ fun x => correct S _ fun p ⟨n, same⟩ => same ▸ rfl

end SecretSBoxes
