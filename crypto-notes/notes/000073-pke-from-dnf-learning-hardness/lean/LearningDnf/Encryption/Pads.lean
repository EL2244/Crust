import LearningDnf.Encryption.PadsFromArray
import LearningDnf.Encryption.Translation
import LearningDnf.ManyKeys

/-! # Pads from a lookup generator, at one scale -/

noncomputable section
namespace LearningDnf.Encryption
open Generic

/-- The overhead τ of an identity is far above its number of blocks. -/
theorem cube_le_overhead {T τ : ℕ} (h : 2 ^ (256 * (T.log2 + 2) ^ 3) ≤ τ) : 256 * (T + 1) ^ 3 ≤ τ :=
  calc 256 * (T + 1) ^ 3 ≤ 256 * (2 ^ (T.log2 + 1)) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_log2_self _)
    _ = 2 ^ (3 * T.log2 + 11) := by ring
    _ ≤ 2 ^ (256 * (T.log2 + 2) ^ 3) :=
      Nat.pow_le_pow_right two_pos (by have := Nat.le_self_pow (n := 3) (by decide) (T.log2 + 2); omega)
    _ ≤ τ := h

/-- **The condition (Pads).** Let the scheme's tables have n = U z coordinates, and let its parameter ω = 2^j exceed a
fixed power of the overhead τ of the identity. Then a lookup generator with pointers of z bits and a hard hint problem
give pads. -/
theorem pads_of_generator : ∃ c, 0 < c ∧ ∀ {κ c₀ W j z n K τ L : ℕ}, Large κ c₀ → Setting c₀ W j → U κ j * z = n →
    0 < K → 0 < z → K * z ≤ 2 ^ z → n ≤ 2 ^ z → Identities K z n τ → τ ^ c ≤ 2 ^ j →
    HasLookupGenerator (τ ^ c * n) K z (L + τ ^ c * n) → HintIsHard (2 * z) (L + τ ^ c * n) → PadsAt κ j z L := by
  obtain ⟨c, manyKeys⟩ := many_keys
  refine ⟨c + 2, by omega, ?_⟩
  rintro κ c₀ W j z n K τ L large setting hn K_pos z_pos key_fits n_le ⟨T, T_pos, blocks, identity⟩ τ_le generator hints
  obtain ⟨tree_fits, U_ge⟩ := ThreeXors.settings_have_room κ c₀ W j large setting
  have cube := cube_le_overhead blocks
  have T_le : T + T + 1 ≤ (T + T + 1) ^ 3 := Nat.le_self_pow (by decide) _
  have two_le : 2 ≤ τ := by omega
  have slack : τ * (τ ^ c + 1) ≤ τ ^ (c + 2) := by
    have : 0 < τ ^ c := Nat.pow_pos (by omega)
    calc _ ≤ τ * (τ * τ ^ c) := Nat.mul_le_mul_left _ (by nlinarith)
      _ = _ := by ring
  have loss : τ ^ c * n + n ≤ τ ^ (c + 2) * n :=
    (Nat.succ_mul ..).ge.trans (Nat.mul_le_mul_right n ((Nat.le_mul_of_pos_left _ (by omega)).trans slack))
  have indices : 24 * (2 ^ j * (2 ^ j * z)) ≤ n :=
    calc _ = 24 * (2 ^ j) ^ 2 * z := by ring
      _ ≤ n := hn ▸ Nat.mul_le_mul_right z U_ge
  have ωz_le : 2 ^ j * z ≤ 2 ^ j * (2 ^ j * z) := Nat.le_mul_of_pos_left _ j.two_pow_pos
  have cylinders_fit : τ ^ c * z + 256 * (T + T + 1) ^ 3 ≤ 2 ^ j * z :=
    calc _ ≤ τ * (τ ^ c * z) + τ * z :=
          Nat.add_le_add (Nat.le_mul_of_pos_left _ (by omega)) (cube.trans (Nat.le_mul_of_pos_right _ z_pos))
      _ = τ * (τ ^ c + 1) * z := by ring
      _ ≤ _ := Nat.mul_le_mul_right z (slack.trans τ_le)
  have room : Room κ j z n (T + T) (τ ^ c) (τ ^ c * z) :=
    ⟨large.1, tree_fits, z_pos, hn.le, by omega, (Nat.mul_le_mul_right _ blocks).trans (slack.trans τ_le), cylinders_fit⟩
  rw [PadsAt, hn]
  exact pads_of_arrays room (by omega) fun f z_le f_le =>
    manyKeys K z n f T τ _ two_le T_pos (by omega) K_pos key_fits z_pos z_le f_le n_le (identity f z_le f_le)
      (generator.mono K_pos (by omega) le_rfl le_rfl (by omega)) (hintIsHard_of_le hints (by omega))

end LearningDnf.Encryption
