import ThreeXors.PublicKeys.Encryption.MaskAndAuthenticate
import ThreeXors.PublicKeys.KeyEncapsulation.SecurityOfChain

/-! # The scheme for one bit

This is a form of the bit encryption scheme of Section 14.4. It has seeds of `n` bits, `3n + 1` steps, blocks of `n + 1`
bits and authenticators of `n` bits. If the encodings are perfectly correct, then all keys but a fraction `2^-n` are
correct (`system_correct`). If they and the generators are secure, then the scheme is secure against chosen ciphertexts
(`system_secure`). -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 4096

namespace Pke.Keys

open Pke.Path

/-- A session key for one bit: a mask, and the key of an authenticator of `n` bits. -/
abbrev Session (n : ℕ) : Type := Cca.Session (Blocks (3 * n + 1) (n + 1)) F2 (Fin n)

variable {R₀ E₀ R₁ E₁ : Type} [Finite R₀] [Nonempty R₀] [Finite R₁] [Nonempty R₁] {n : ℕ}
  {S : Parts n (3 * n) (n + 1) (Session n) R₀ E₀ R₁ E₁} (correct : S.Correct 0)
include correct

/-- With perfectly correct encodings, a key can err only if some seed opens its hidden branch. -/
theorem system_correct : S.kem.system.Correct (1 / 2 ^ n) :=
  (Cca.Kem.system_correct (Parts.kem_correct correct)).trans_eq (by rw [mul_zero, zero_add])

omit correct in
/-- The losses of the encapsulation and of the authenticator add up to `O(s n) (ε + 2^-n)` for an adversary of size
`s`. -/
private theorem total_loss_le {ε : ℝ} (pos : 0 ≤ ε) (s : ℕ) :
    2 * (((3 * n : ℕ) + 2) * 0 + 1 / 2 ^ n + 2 * s * (Parts.loss n (3 * n) (n + 1) ε 0 (1 / 2 ^ n) + 1 / 2 ^ n) +
      Parts.loss n (3 * n) (n + 1) ε 0 (1 / 2 ^ n)) ≤ 48 * (s + 1) * (n + 1) * (ε + 1 / 2 ^ n : ℝ) := by
  have kem : Parts.loss n (3 * n) (n + 1) ε 0 (1 / 2 ^ n) + 1 / 2 ^ n ≤ 12 * (n + 1) * (ε + 1 / 2 ^ n) :=
    calc _ = 12 * (n + 1) * ε + (3 * n + 6) * (1 / 2 ^ n : ℝ) := by simp only [Parts.loss]; push_cast; ring
      _ ≤ 12 * (n + 1) * ε + 12 * (n + 1) * (1 / 2 ^ n : ℝ) := by gcongr; linarith [n.cast_nonneg (α := ℝ)]
      _ = _ := by ring
  calc _ = 2 * (2 * s + 1) * (Parts.loss n (3 * n) (n + 1) ε 0 (1 / 2 ^ n) + 1 / 2 ^ n : ℝ) := by ring
    _ ≤ 2 * (2 * s + 1) * (12 * (n + 1) * (ε + 1 / 2 ^ n) : ℝ) := by gcongr
    _ ≤ 2 * (2 * s + 2) * (12 * (n + 1) * (ε + 1 / 2 ^ n) : ℝ) := by gcongr; norm_num
    _ = _ := by ring

/-- The scheme of the chain is secure against chosen ciphertexts. Here `c` is the size of the reductions, and `L` bounds
the lengths of a capsule and a session key. -/
theorem system_secure [Bits E₀] [Bits E₁] {c L s σ : ℕ} {ε : ℝ} (small : S.Small c) (secure : S.Secure σ ε)
    (lens : len (Blocks (3 * n + 1) (n + 1)) + len (Session n) + 1 ≤ L)
    (size : 100 * (s + 1) * L * (c + 1) + 2 * c ≤ σ) :
    S.kem.system.Secure s (48 * (s + 1) * (n + 1) * (ε + 1 / 2 ^ n)) := by
  -- A secret of 3n + 1 bits is long enough to extract a seed within distance 2^-n of uniform.
  have long : (2 : ℝ) ^ n ≤ 4 * (1 / 2 ^ n) ^ 2 * 2 ^ (3 * n + 1) :=
    (le_mul_of_one_le_left (by positivity) one_le_two).trans (two_mul_two_pow_le (3 * n).le_succ)
  have kem := Parts.kem_secure secure correct small n.succ_pos size (by positivity) long
  have system := Cca.Kem.system_secure kem (Parts.kem_binding correct) (Nat.mul_le_mul_left _ lens)
  rw [Fintype.card_fin] at system
  exact fun σ _ A₁ A₂ h₁ h₂ => (system σ A₁ A₂ h₁ h₂).trans (total_loss_le secure.long.nonneg s)

end Pke.Keys
