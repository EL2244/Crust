import TweakableRounds.SecretKeys
import TweakableRounds.OneBlock.Cascade
import TweakableRounds.OneBlock.BareTweak

/-!
# Ciphers on one block (Section 11)

Each of the three ciphers is a network of width one.
-/

noncomputable section
namespace TweakableRounds
open Cryptography Equiv

/-- **Corollary 11.1.** Neighbouring layers share a hash function, as (Forward) and (Backward) allow. -/
theorem even_mansour : Statements.EvenMansour := by
  intro Tw _ n r q p δ H hr hδ xor uniform small
  have secure := general (Str n) Tw 1 r q p δ _ le_rfl hr hδ (forward_cascadeLayers xor uniform)
    (backward_cascadeLayers xor uniform) (by simpa [mul_assoc] using small)
  simpa [mul_assoc] using secure.one_block network_cascadeLayers

/-- **Corollary 11.2.** Once the block ciphers are replaced by uniform permutations, the cipher is tweakable Even–Mansour with a
shifted hash family and no queries to the S-boxes. -/
theorem lrw2 : Statements.LRW2 := by
  intro Tw _ n r q δ H E D hr xor hδ small hD
  have secure := even_mansour Tw n r q 0 δ (shifted H) hr (le_trans (by positivity) hδ) xor.shifted
    (almostUniform_shifted H hδ) (by simpa using small)
  refine ⟨by simpa using reduction_atMost cascadeProgram_computes E hD,
    advantage_withBlockCipher_le cascadeProgram_computes E hD ?_⟩
  simpa [withBlockCipher_shifted] using secure.queryIndist

/-- **Corollary 11.3.** Cascaded LRW1 is a network with independent universal layers. -/
theorem lrw1 : Statements.LRW1 := by
  intro n r q hr small
  rcases q.eq_zero_or_pos with rfl | hq
  · rintro (b | _) hD
    · cases b <;> simp [QueryAlg.advantage]
    · exact hD.elim
  have big : (0 : ℝ) < 2 ^ n - 1 := by linarith [(by positivity : (0 : ℝ) < (r + 1) ^ 2 * q)]
  have secure := main (Str n) (Str n) 1 r q 0 _ (fun _ => (unif _).map tweakLayer) le_rfl hr (one_div_pos.2 big).le
    (fun _ => superUniversal_tweakLayer big) (by
      simp only [Nat.cast_one, Nat.cast_zero, mul_one, one_mul, zero_add]
      rw [← mul_assoc, mul_one_div, div_le_iff₀ big]
      linarith)
  rw [Law.pi_map] at secure
  have real : (law fun P : Fin (r + 2) → Perm (Str n) => access (cascadedLRW1 P)) =
      withBlockCipher ((unif _).iid (Fin (r + 1))) (fun P S => cascadedLRW1 (merge P S)) (unif _) :=
    Law.ext' fun φ => (ex_merge fun P => φ (access (cascadedLRW1 P))).symm
  rw [real]
  exact (secure.one_block network_tweakLayer).queryIndist.mono le_rfl (by simp [div_eq_mul_inv, mul_assoc])

end TweakableRounds
