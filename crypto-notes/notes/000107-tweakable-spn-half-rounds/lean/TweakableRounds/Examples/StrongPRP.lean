import TweakableRounds.Time
import Shared.Cryptography.Definitions.Pseudorandomness

/-!
# From a strong pseudorandom permutation to a wide tweakable cipher

A test of the definitions for running time. Here the assumption and the conclusion of `SecretSBoxesTimed` are both put in the shared
library's terms, in which an attacker is a circuit of size `S` and each bit of an answer costs a gate.
-/

noncomputable section
namespace TweakableRounds
open Complexity Cryptography Equiv Function

/-- With tweaks of `k` bits, no circuit of size `S` tells the network from an ideal tweakable cipher. -/
theorem oracleIndist_of_strongPRP {K : Type} [Finite K] [Nonempty K] {k n w r S ℓ e : ℕ} {δ η : ℝ} {E : K → Perm (Str n)}
    {layer : Fin (r + 1) → Law (Layer (Str k) (Str n) w)} (hw : 1 ≤ w) (hr : 1 ≤ r) (hδ : 0 ≤ δ)
    (universal : ∀ i, SuperUniversal δ (layer i)) (small : (r + 1) ^ 2 * w * (w * (w * S) * δ) ≤ 1 / 4)
    (cheap_layers : ∀ i, ∀ T ∈ (layer i).support, HasCirc (access T) ℓ) (cheap_cipher : ∀ key, HasCirc (bothWays (E key)) e)
    (sprp : StrongPRP E (S + overhead n w r S ℓ e + w * S * n) η) :
    OracleIndist S (r * η + 64 * r * S * (4 * (w * (w * S) * δ)) ^ r)
      (withBlockCipher (Law.pi layer) network (law E)) (idealCipher (Str k) _) := by
  classical
  have strings : Bijective (bits : Str k × Bool × (Fin w → Str n) → _) :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨Faithful.inj, by simp [card_idx, pow_add, ← pow_mul, mul_comm]⟩
  refine (secret_sboxes_timed (Str k) n w r S S ℓ e δ η layer (law E) hw hr hδ universal cheap_layers (fun π mem => ?_)
    (.of_oracleIndist (by rwa [show len (Str n) = n by simp])) small).oracleIndist strings
  obtain ⟨key, -, rfl⟩ := Law.mem_support_map.1 mem
  exact cheap_cipher key

end TweakableRounds
