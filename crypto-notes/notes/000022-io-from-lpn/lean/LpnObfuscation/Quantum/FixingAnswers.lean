import LpnObfuscation.General.Covers
import LpnObfuscation.General.Weaker
import ThreeXors.PostQuantum.ChosenCiphertexts

/-! # From the gates back to quantum attackers (Section 12, Step 4)

Three XORs turns quantum attackers into gates, by sampling once and for all their answers to every input. Such gates distinguish
whatever the attackers can. They also account for chosen ciphertexts, because a distinguisher that holds a punctured key can answer
the decryption queries itself. Here we only restate these two facts in terms of levels. -/

noncomputable section
namespace LpnObfuscation
open Complexity Cryptography Shared.Quantum
open ThreeXors.PostQuantum (Simulates secure_of_punctured)

theorem covers_of_simulates {G : GateSet} {gates : Set QGate} {advice : Advice} (finite : IsGateSet gates)
    (h : Simulates G gates advice) : ∃ c, Covers G (.quantum gates finite advice) c := by
  refine ⟨16, fun {k L μ ν} pos hμ hν close => ?_, fun {E L} pos _ punctured => ?_⟩
  · have quantum := h (ε := 1 / 2 ^ (L + 1)) (Nat.two_pow_pos (L + 1)) (sampler_mono hμ (two_pow_le L.le_succ))
      (sampler_mono hν (two_pow_le L.le_succ))
      (close.mono (by rw [← pow_succ']; exact two_pow_le (by omega)) (inv_two_pow_le (by omega)))
    exact Attackers.Indist.mono (V := .quantum gates finite advice) quantum (two_pow_le L.le_succ)
      (by push_cast; exact (inv_two_pow_add_self L).le)
  · have room : 10000 * (2 ^ L) ^ 2 ≤ 2 ^ (16 * L) :=
      le_trans (by rw [← pow_mul, pow_add]; omega) (two_pow_le (a := L * 2 + 14) (by omega))
    have quantum := secure_of_punctured ⟨finite.isUnitary, finite.contains⟩ h punctured (Nat.two_pow_pos L) room
    rwa [Nat.cast_pow, Nat.cast_ofNat] at quantum

end LpnObfuscation
