import NoisyXor.Pads.Splitting.Lifted
import LpnObfuscation.ThreeXors.Quoted

/-! # Proposition 8.6 against circuits with extra gates

The proof in `ThreeParts`, with the lemmas of Three XORs beneath it, only runs its attacker. So it is valid word for word when
attackers have extra gates. The module `Lifted` is that copy. A command makes it, and the kernel checks it. -/

namespace NoisyXor.Pads
open LpnObfuscation
open Generic (inv Tables U)

/-- **Proposition 8.6.** If every layout has a pseudorandom array of tables with three parts, then there are pads. The tree
has up to `2 ^ (ω z)` nodes, and each takes an array of its own. -/
theorem pads_of_three_parts {G : ExtraGates.Gates} {κ j z T τ L : ℕ} (room : Splitting.Room κ j z T τ)
    (arrays : ∀ X : Layout (U κ j * z) T, ∃ (r : ℕ) (F : Fin (r + 1) → Tables (4 * (2 ^ j * (2 ^ j * z))) (U κ j * z)),
      Quoted.Pseudorandom G (fun k => (F k).flat) (2 ^ (L + 2 ^ j * z)) (inv (L + 2 ^ j * z)) ∧
        ∀ k α β, X.ThreeParts τ (2 ^ j * z) (F k α β)) :
    Quoted.Pads G κ (2 ^ j) z (U κ j * z) (2 ^ L) (inv L) := by
  have advantage (u : ℕ) : (2 ^ u : ℕ) * inv (L + u) = inv L := by
    simp only [inv]; push_cast; rw [pow_add]; field_simp
  have pads : Quoted.Pads G κ (2 ^ j) z (U κ j * z) (2 ^ (L + 2 ^ j * z)) (inv L) := by
    rw [← advantage (2 ^ j * z)]
    exact Lifted.m11.NoisyXor.Pads.Splitting.three_parts_give_pads G κ j z T τ _ _ room arrays (by rw [inv]; positivity)
  intro col valid depth inner D S
  obtain ⟨r, P, Q, blind, hidden⟩ := pads col valid depth inner D S
  exact ⟨r, P, Q, blind, fun A ⟨s, c, cost, circuit⟩ =>
    hidden A ⟨s, c, cost.trans (Nat.pow_le_pow_right two_pos (by omega)), circuit⟩⟩

end NoisyXor.Pads
