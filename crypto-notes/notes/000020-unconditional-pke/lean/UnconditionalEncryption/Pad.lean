import UnconditionalEncryption.Definitions
import Shared.Complexity.LinearSize.Spielman

/-!
# Compressing the key bits (Lemma 14.1)

Eve can learn any one key bit, but not a constant fraction of them. So every parity of the pad has to involve that many. A parity
`a` of the pad `G κ` is the parity `a G` of the key bits, so this says that `G` generates a good code. Spielman's codes have encoders
of linear size, and the circuit for the pad is such an encoder run backwards.
-/

noncomputable section
namespace UnconditionalEncryption
open Complexity Matrix

/-- **Lemma 14.1.** A linear map from `k = O(ℓ)` bits to `ℓ` bits, with a circuit of `O(ℓ)` gates that is written in polynomial
time, such that every parity of its output involves at least `3ℓ` of its inputs. -/
theorem exists_pad : ∃ (c₀ : ℕ) (k : ℕ → ℕ) (G : ∀ ℓ, Matrix (Fin ℓ) (Fin (k ℓ)) F2), PTime enc k ∧
    UCirc enc (fun ℓ (κ : Str (k ℓ)) => G ℓ *ᵥ κ) (fun ℓ => c₀ * max ℓ 1) ∧
    ∀ ℓ, 1 ≤ ℓ → (k ℓ).isPowerOfTwo ∧ k ℓ ≤ c₀ * ℓ ∧ ∀ a : Str ℓ, a ≠ 0 → 3 * ℓ ≤ hammingNorm (a ᵥ* G ℓ) := by
  obtain ⟨C, pos, codes⟩ := exists_linearSize_code
  -- The length of the code is the first power of two that allows the distance `3ℓ`.
  let k (ℓ : ℕ) := 2 ^ (Nat.log 2 (C * (3 * max ℓ 1)) + 1)
  have long (ℓ) : C * (3 * max ℓ 1) ≤ k ℓ := (Nat.lt_pow_succ_log_self one_lt_two _).le
  have short (ℓ) : k ℓ ≤ 6 * C * max ℓ 1 :=
    (Nat.mul_le_mul_right 2 (Nat.pow_log_le_self 2 (Nat.mul_pos pos (by omega)).ne')).trans_eq (by ring)
  have hk : PTime enc k := .powNat (.const 2) (by ptime) (PBound.of_le (PTime.pbound (by ptime)) short)
  obtain ⟨G, -, transposed, distance⟩ := codes (ℓ := fun ℓ => ℓ) (d := fun ℓ => 3 * max ℓ 1) .self (by ptime) hk
    fun ℓ => ⟨by omega, by omega, long ℓ⟩
  refine ⟨6 * C, k, G, hk, transposed.mono fun ℓ => (long ℓ).trans (short ℓ), fun ℓ one_le => ⟨⟨_, rfl⟩, ?_, ?_⟩⟩
  · exact (short ℓ).trans_eq (by rw [max_eq_left one_le])
  · exact fun a nonzero => le_trans (by omega) (distance ℓ a nonzero)

end UnconditionalEncryption
