import SecretSBoxes.OtherConstructions.Translation
import BlockCiphers.SecretSBoxes

/-!
# Public keys from two Feistel networks and another MAC

The argument is in `BlockCiphers/SecretSBoxes.lean`, in the project `block-ciphers`. Like the paper, it goes through sample
systems (Definition 9.3). It takes an integer `ρ`, which is enough because an attacker can ignore some of its samples.
-/

set_option synthInstance.maxSize 4096
namespace SecretSBoxes.OtherConstructions
open Filter
open BlockCiphers.SecretSBoxes (secret_sboxes_give_encryption)

/-- What holds for all integers `n ≥ K ^ (1 / d)`, whatever `d` is, holds for some integer `n ≤ K ^ ε`. -/
theorem exists_integer_exponent {P : (K n : ℕ) → Prop} (h : ∀ d, 0 < d → ∃ K₀, ∀ K ≥ K₀, ∀ n, K ≤ n ^ d → P K n) {ε : ℝ}
    (pos : 0 < ε) : ∀ᶠ K : ℕ in atTop, ∃ n : ℕ, n ≤ (K : ℝ) ^ ε ∧ P K n := by
  obtain ⟨d, d_pos, small⟩ := Real.exists_nat_pos_inv_lt pos
  have room {δ : ℝ} (_ : 0 < δ) (_ : δ < ε) : ∀ᶠ K : ℕ in atTop, ⌈(K : ℝ) ^ δ⌉₊ ≤ (K : ℝ) ^ ε := by growth
  filter_upwards [eventually_atTop.2 (h d d_pos), room (by positivity) small] with K all room
  refine ⟨_, room, all _ ((Nat.cast_le (α := ℝ)).1 ?_)⟩
  rw [Nat.cast_pow]
  exact (Real.rpow_inv_natCast_pow K.cast_nonneg d_pos.ne').ge.trans (pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) d)

theorem feistel_gives_public_keys : FeistelGivesPublicKeys := fun ε pos => by
  filter_upwards [exists_integer_exponent secret_sboxes_give_encryption pos]
  rintro K ⟨n, small, ⟨-, -, key⟩, -, codebook, -⟩ ρ large
  refine ⟨givesPublicKeys_of key (small.trans large) fun _ hard => hard.keyRecoveryIsHard ?_,
    givesPublicKeys_of codebook (small.trans large) fun _ hard => hard.codebookRecoveryIsHard ?_⟩
  · exact fun _ _ _ ⟨_, admissible, hard⟩ => ⟨_, hard, feistel_design admissible⟩
  · exact fun _ _ _ hard => ⟨_, hard, by rintro _ ⟨_, S, admissible, rfl⟩; exact isFeistel admissible S⟩

theorem four_branches_give_public_keys : FourBranchesGivePublicKeys := fun ε pos => by
  filter_upwards [exists_integer_exponent secret_sboxes_give_encryption pos]
  rintro K ⟨n, small, ⟨-, key, -⟩, -⟩ ρ large
  refine givesPublicKeys_of key (small.trans large) fun _ hard => hard.keyRecoveryIsHard ?_
  exact fun _ _ _ ⟨Λ, hard⟩ => ⟨_, hard, fourBranch_design Λ⟩

theorem pmac_gives_public_keys : PmacGivesPublicKeys := fun ε pos => by
  filter_upwards [exists_integer_exponent secret_sboxes_give_encryption pos]
  rintro K ⟨n, small, -, -, -, codebook⟩ ρ large
  refine givesPublicKeys_of codebook (small.trans large) fun _ hard => hard.codebookRecoveryIsHard ?_
  exact fun _ _ _ hard => ⟨_, hard.onBlocks, by rintro _ ⟨_, ⟨S, g, rfl⟩, rfl⟩; exact isPmac S g⟩

end SecretSBoxes.OtherConstructions
