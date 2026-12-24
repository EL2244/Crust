import SecretSBoxes.Cipher.Assumptions
import SecretSBoxes.Cipher.Codebook
import SecretSBoxes.Cipher.Key
import SecretSBoxes.Cipher.MDS

/-!
# Public keys from the cipher with three layers (Theorems 9.2 and 4.1)

One S-box of the middle layer ties a diagonal of the plaintext to a column of the ciphertext (`Cipher/Middle`). This link is
used twice. It makes each sample show a function of two sums of lookups at a uniform point, which gives public keys if the
cipher is hard to compute (`Cipher/Codebook`). And it turns the codebook into linear equations for the S-boxes, so that the
cipher is hard to compute if a key is hard to find (`Cipher/Key`).
-/

set_option synthInstance.maxSize 4096
namespace SecretSBoxes
open Complexity Filter Cipher

/-- **Lemma 9.11, second claim.** Computing the cipher is as hard as finding a key, up to a power of `N` in the size. -/
theorem Cipher.codebook_is_as_hard {K : ℕ} (hK : 2 ≤ K) : ∃ q : ℕ, ∀ᶠ w in atTop, ∀ M Z,
    HardForSomeKey K w M ((Z + 1) * N w ^ q) → CodebookIsHard K w M Z := by
  obtain ⟨c, recover⟩ := codebook_reveals_a_key K hK
  obtain ⟨q, total⟩ : PolyInN fun w => N w ^ c + Fintype.card (Block K w) := by poly_in_N
  refine ⟨q, ?_⟩
  filter_upwards [recover, eventually_ge_atTop 1] with w recover hw M Z hard
  refine (HardForSomeKey.smaller K _ _ (le_trans ?_ (Nat.mul_le_mul_left _ (total w hw))) hard).codebookIsHard recover
  exact Nat.le.intro (k := Z * N w ^ c + Fintype.card (Block K w)) (by ring)

theorem Cipher.key_recovery_suffices {K : ℕ} {ρ : ℝ} (hK : 2 ≤ K) (h : GivesPublicKeys (CodebookIsHard K) ρ) :
    GivesPublicKeys (HardForSomeKey K) ρ := by
  obtain ⟨q, as_hard⟩ := codebook_is_as_hard hK
  refine h.of_reduction (q + 1) (HardForSomeKey.smaller K) ?_
  filter_upwards [as_hard, eventually_ge_atTop 1] with w as_hard hw Z hZ hard
  refine as_hard _ Z (HardForSomeKey.smaller K _ _ ?_ hard)
  rw [pow_succ', ← mul_assoc]
  exact Nat.mul_le_mul_right _ (le_trans (by omega) (Nat.mul_le_mul_left Z (Nat.pow_le_pow_right two_pos hw)))

/-- **Theorem 9.2.** -/
theorem cipher_worst_case_suffices : CipherWorstCaseSuffices := fun ε pos => by
  filter_upwards [codebook_gives_public_keys ε pos, eventually_ge_atTop 2] with K codebook hK ρ hρ
  exact ⟨key_recovery_suffices hK (codebook ρ hρ), codebook ρ hρ⟩

/-- **Theorem 4.1.** MDS matrices are admissible, and a circuit that fails on a uniform key fails on some key. -/
theorem cipher_gives_public_keys : CipherGivesPublicKeys := fun ε pos => by
  filter_upwards [cipher_worst_case_suffices ε pos] with K worstCase ρ hρ Λ mds
  exact (worstCase ρ hρ).1.of_imp (mds.mono fun w mds Z hard => hard.hardForSomeKey (admissible_of_isMDS mds))

end SecretSBoxes
