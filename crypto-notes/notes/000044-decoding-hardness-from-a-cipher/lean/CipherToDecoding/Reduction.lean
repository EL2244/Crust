import CipherToDecoding.Cycle
import CipherToDecoding.Garbling
import CipherToDecoding.Rates
import CipherToDecoding.Reduction.Masks
import CipherToDecoding.Reduction.Scales

/-!
# Making a random code

The steps of Section 4, put together.
-/

namespace CipherToDecoding
open Filter Shared

/-- **Proposition 10.4.** -/
theorem Setting.lowNoiseDecodingHard (S : Setting) : LowNoiseDecodingHard := by
  -- the noisy equations, under keys of our own, give masks
  obtain ⟨masks, sparse⟩ := S.masks
  -- a cycle of masks, closed by the seed, gives a matrix that looks uniform although it has a sparse solution
  obtain ⟨planted⟩ := S.planted masks sparse fun s => Fin (2 ^ (2 * s))
  -- garbling joins many such matrices into a random decoding problem whose solution contains the key
  obtain ⟨few⟩ := S.fewChecks planted
  -- the errors of the equations turn few parity checks into many
  exact few.lowNoiseDecodingHard masks

/-- Proposition 10.4 in terms of exponents. If the cipher is pseudorandom at the cost `2 ^ n ^ α`, the masks can use a
block length a little above `s ^ (1 / α)`, where the degree of the rounds is a little above `s ^ (y / α)`. -/
theorem Family.lowNoiseDecodingHard {y α ξ : ℝ} (E : Family y) (random : E.PseudorandomOnDense α) (pos : 0 < α)
    (lt : α < 1) (le : α ≤ y) (one_le : 1 ≤ ξ) (budget : y / α + ξ < 3)
    (seed : ∀ (I : ℕ → Type) [∀ s, Fintype (I s)] [∀ s, Nonempty (I s)],
      PolyBounded (fun s => Fintype.card (I s)) → Nonempty (Seed ξ I)) : LowNoiseDecodingHard := by
  obtain ⟨ρ, above, below⟩ := exists_between (lt_sub_iff_add_lt.2 budget)
  obtain ⟨masking, degree⟩ := E.secure_of_degree random pos lt (pos.trans_le le) above
  obtain ⟨seed⟩ := seed (fun s => ZMod (masking.cipher s).n) (by simpa only [ZMod.card] using masking.poly)
  exact Setting.lowNoiseDecodingHard
    { ρ, ξ, masking, degree, seed
      one_le_ρ := ((one_le_div pos).2 le).trans above.le
      one_le_ξ := one_le
      budget := by linarith
      longer := fun _ => E.secure_of_length random pos lt }

end CipherToDecoding
