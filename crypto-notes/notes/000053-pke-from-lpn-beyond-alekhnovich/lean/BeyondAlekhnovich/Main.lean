import BeyondAlekhnovich.Scheme.Secure
import BeyondAlekhnovich.Scheme.Efficient
import BeyondAlekhnovich.Scheme.MoreNoise
import BeyondAlekhnovich.UniformNoise.Hides
import Shared.Cryptography.Strings

/-!
# Public-key encryption from LPN at any inverse-polynomial noise rate (Theorem 1.2)

Sparse LPN errors already fit into a thin border, but only with a secret that is longer than the number of matrices. The
proof frees the length of the secret from both the size and the number of the matrices.

1. `Rewriting`: packing the errors makes a few Kronecker products plus noise of low rank look uniform, at any size.
2. `Shortening`, `UniformFactor`, `Kronecker`: encrypting a short seed, round after round, does the same for any number
   of matrices.
3. `SecretList`, `MatrixPads`: fast matrix multiplication leads back to one short secret, but the noise now depends on
   the public list.
4. `Garbling`, `UniformNoise`: a garbled circuit makes the noise independent again, and it can even be made uniform.

This gives `border_noise_hides`. It remains to take the side `J` of the array to be the length of the secret, and then
to choose the size of the matrices large enough for this `J`.
-/

noncomputable section
namespace BeyondAlekhnovich
open Complexity Cryptography Filter Shared

theorem secure_at_some_size : SecureAtSomeSize := by
  intro δ pos hard
  obtain ⟨a, hides⟩ := border_noise_hides δ pos hard 1
  obtain ⟨m, hides⟩ := (hides (a + 1)).exists
  refine ⟨a, m + 1, secure_if_noise_hides (· ^ a) (· ^ (m + 1)) _ (PolyBounded.id.pow _) (PolyBounded.id.pow _)
    (hides.of_reduces (.linear (monotonic_indist _ _) (monotonic_indist _ _) (.const 1) (.const 1) (.const 1) ?_))⟩
  filter_upwards [eventually_ge_atTop 32] with n large S ε _ h
  have members : n ^ a + 1 ≤ n ^ (a + 1) := Nat.pow_lt_pow_right (by omega) a.lt_succ_self
  have arms : n ^ m ≤ n ^ (m + 1) / 32 := (Nat.le_div_iff_mul_le (by omega)).2 (Nat.mul_le_mul_left _ large)
  rw [one_mul] at h
  rw [Nat.cast_one, one_mul]
  exact HidesSecret.widen h members arms arms

/-- **Theorem 1.2.** The scheme is run with the parameter `n + 1`, so that its matrices are never empty. -/
theorem encryption_from_lpn : EncryptionFromLPN := by
  intro δ pos hard
  obtain ⟨a, m, secure⟩ := secure_at_some_size δ pos hard
  have secure : Polynomially fun n => (uniformScheme ((n + 1) ^ a) ((n + 1) ^ m)).CPA :=
    Level.comp (k := (· + 1)) (c := 1) secure (by monotonic) (.of_forall (by simp))
  obtain ⟨p, s, c, E, fast, same⟩ :=
    (uniform_scheme_efficient (fun n => (n + 1) ^ a) (fun n => (n + 1) ^ m) (by efficient) (by efficient)).on_strings
      (by ptime) (by ptime) (by ptime)
  refine ⟨p, s, c, E, fast, fun n => (same n 0 0).1 (uniform_scheme_correct _ _ (Nat.pow_pos n.succ_pos)), ?_⟩
  exact secure.of_reduces (.linear (by monotonic) (by monotonic) (.const 2) (.const 1) (.const 2)
    (.of_forall fun n S ε _ h => by simpa using ((same n _ ε).2.2 h.hides).cpa))

end BeyondAlekhnovich
