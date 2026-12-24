import Homomorphic.Background.Vectors

/-! # Polynomial time gives polynomial size -/

noncomputable section
namespace Homomorphic
open Complexity Cryptography Shared

theorem exists_circuit_size {X Y : ℕ × ℕ → Type} [∀ a, Bits (X a)] [∀ a, Coded (X a)] [∀ a, Coded (Idx (X a))] [∀ a, Bits (Y a)]
    [∀ a, Coded (Y a)] [∀ a, Coded (Idx (Y a))] (f : ∀ a, X a → Y a) (hf : PTime (ext enc X) fun p => f p.1 p.2)
    (hX : PSpace enc X := by ptime) (hY : PSpace enc Y := by ptime) :
    ∃ p, PolyBounded p ∧ ∀ a b S, a ≤ S → b ≤ S → HasCirc (f (a, b)) (p S) := by
  obtain ⟨s, ⟨c, bound⟩, circ⟩ := hf.hasCirc hX hY
  refine ⟨fun S => (4 * S + 4) ^ c, by fun_prop, fun a b S ha hb => (circ _).mono ((bound _).trans (Nat.pow_le_pow_left ?_ c))⟩
  have : (enc (a, b)).size = (enc a).size + (enc b).size + 1 := rfl
  rw [size_enc_nat, size_enc_nat] at this
  omega

end Homomorphic
