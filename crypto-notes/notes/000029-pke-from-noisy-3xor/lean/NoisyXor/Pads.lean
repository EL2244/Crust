import NoisyXor.Pads.Array
import NoisyXor.Pads.Constants
import NoisyXor.Pads.Parameters
import NoisyXor.Pads.Splitting.WithGates

/-! # Pads (Section 8)

Three XORs makes pads from any pseudorandom table that is a short sum of products on two sets of coordinates. We extend its
identities to admit a third summand, with very few ones on a small set (`Pads/Summands`, `Pads/Splitting`). Then we take a
noisy lookup matrix apart, in rounds: the errors go to the small set, the words to the middle set and the remainder to the
large set. -/

noncomputable section
namespace NoisyXor
open Complexity Cryptography Filter NoisyXor.Pads
open Generic (E U)

/-- **(Pads)** in Proposition 8.1, for every large `ω = 2 ^ j`. -/
theorem pads_of_matrices {κ : ℕ} (hκ : 0 < κ) (x : ℕ) : ∀ᶠ j in atTop, ∀ G,
    Gives (NoisyMatrices G x (8 * Generic.U κ j)) fun z L =>
      LpnObfuscation.Quoted.Pads G κ (2 ^ j) z (Generic.U κ j * z) (2 ^ L) (Generic.inv L) := by
  filter_upwards [exists_constants hκ x]
  rintro j ⟨T, e, K, hT, hK, stretch, rounds, large⟩ G
  have : NeZero T := ⟨hT.ne'⟩
  have hU : U κ j = 2 ^ (E κ * j) := by rw [U, ← pow_mul, mul_comm]
  have j_le : j ≤ E κ * j :=
    Nat.le_mul_of_pos_left _ (by rw [Generic.E]; cases Generic.segments κ <;> simp [Generic.exponent])
  generalize E κ * j = I at *
  -- The tree, the array and the `I` rounds together cost `C z` levels.
  obtain ⟨C, cost⟩ : ∃ C, ∀ z, 2 ^ j * z + 2 * z + 8 * (2 ^ j * (2 ^ j * z)) + 2 ^ I * z +
      I * ((6 + 2 * 2 ^ I * (K + (I * T + 1))) * z) = C * z :=
    ⟨2 ^ j + 2 + 8 * (2 ^ j * 2 ^ j) + 2 ^ I + I * (6 + 2 * 2 ^ I * (K + (I * T + 1))), fun z => by ring⟩
  refine ⟨C + 2, by omega, ?_⟩
  filter_upwards [large, eventually_ge_atTop (K + 4), show ∀ᶠ z : ℕ in atTop, 10 * (C * z) ≤ 2 ^ z by growth]
  rintro z ⟨room, identity⟩ hz linear L hL matrices
  have cost := cost z
  have quarter : 2 ^ 2 * L ≤ 2 ^ z := (Nat.mul_le_mul_left _ hL).trans <| (pow_add ..).ge.trans <| two_pow_le <| by
    have : z / (C + 2) ≤ z / 2 := Nat.div_le_div_left (by omega) two_pos
    omega
  have slack : I * (2 * z + 1) + z ≤ 2 ^ j * z :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left I (show _ ≤ 3 * z by omega)) z).trans
      (le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right z rounds))
  -- By Proposition 8.6 it is enough to have a pseudorandom array with three parts, for every layout.
  refine pads_of_three_parts room ?_
  rw [hU] at matrices ⊢
  intro X
  have size (W : Finset (Fin (2 ^ I * z))) : W.card ≤ 2 ^ I * z := by simpa using W.card_le_univ
  -- The rounds give a matrix with three parts, and we read it as an array.
  obtain ⟨P, _, _, few, parts⟩ := hasThreeParts_of_matrices (top := L + C * z)
    (L := L + 2 ^ j * z + 2 + (4 * (2 ^ j * (2 ^ j * z)) + 4 * (2 ^ j * (2 ^ j * z)) + 2 ^ I * z))
    (fun L' h => matrices z (Nat.div_le_self _ _) L' (by rw [add_mul, mul_add]; omega))
    identity hK (by omega) (by omega) slack (Nat.mul_le_mul_right z (two_pow_le j_le)) (size X.small) (size X.middle)
    (by omega) (by omega)
  exact parts.array X few (le_trans (by omega) (two_pow_le (show z ≤ 2 ^ j * z by omega)))

end NoisyXor
