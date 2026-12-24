import WorstCaseLpn.Definitions
import Shared.Cryptography.Monotonic
import Shared.LinearAlgebra.GrowthTactic

/-! # Scales

Every length in the proof is a fixed power of one large number `T`, the scale. The paper's `N` is `T ^ n` for a large constant
`n`, so the factors that it absorbs into `N ^ γ` are the powers of `T` that do not depend on `n`. A reduction may multiply the
size of the attacker by a fixed power of `T`. -/

noncomputable section
namespace WorstCaseLpn
open Complexity Cryptography Filter

theorem tendsto_two_pow : Tendsto (fun z : ℕ => 2 ^ z) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt one_lt_two

namespace SparseLPN
variable {P : SparseLPN} {Q R : ℕ → ℕ → Prop}

theorem Hard.mono {N S S' : ℕ} (hard : P.Hard N S) (le : S' ≤ S) : P.Hard N S' :=
  fun ⟨D, small, solves⟩ => hard ⟨D, small.mono le, solves⟩

/-- The assumption gives the claim `Q T S` about the scale `T` and attackers of size `S`. For `T = 2 ^ z` and `S ≤ 2 ^ K`, it is
used only at the lengths from `T` to `T ^ c`, and against the size `2 ^ K * T ^ c`. -/
def Gives (P : SparseLPN) (Q : ℕ → ℕ → Prop) : Prop :=
  ∃ c, ∀ᶠ z in atTop, ∀ K, (∀ u, z ≤ u → u ≤ c * z → P.Hard (2 ^ u) (2 ^ (K + c * z))) → ∀ S ≤ 2 ^ K, Q (2 ^ z) S

theorem Gives.and (hQ : P.Gives Q) (hR : P.Gives R) : P.Gives fun T S => Q T S ∧ R T S := by
  obtain ⟨c, hQ⟩ := hQ
  obtain ⟨d, hR⟩ := hR
  refine ⟨c + d, ?_⟩
  filter_upwards [hQ, hR] with z hQ hR K hard S small
  rw [add_mul] at hard
  exact ⟨hQ K (fun u lo hi => (hard u lo (by omega)).mono (Nat.pow_le_pow_right two_pos (by omega))) S small,
    hR K (fun u lo hi => (hard u lo (by omega)).mono (Nat.pow_le_pow_right two_pos (by omega))) S small⟩

/-- A reduction that costs `T ^ d` gates. -/
theorem Gives.reduce (h : P.Gives Q) (d : ℕ) (reduction : ∀ᶠ T in atTop, ∀ S, Q T (S + T ^ d) → R T S) : P.Gives R := by
  obtain ⟨c, h⟩ := h
  refine ⟨c + d + 1, ?_⟩
  filter_upwards [h, tendsto_two_pow.eventually reduction, eventually_ge_atTop 1]
    with z h reduction pos K hard S small
  rw [add_mul, add_mul, one_mul] at hard
  refine reduction S (h (K + d * z + 1)
    (fun u lo hi => (hard u lo (by omega)).mono (Nat.pow_le_pow_right two_pos (by omega))) _ ?_)
  have := Nat.pow_le_pow_right two_pos (K.le_add_right (d * z))
  have := Nat.pow_le_pow_right two_pos ((d * z).le_add_left K)
  rw [← pow_mul']
  omega

/-- A step that costs nothing. -/
theorem Gives.imp (h : P.Gives Q) (step : ∀ᶠ T in atTop, ∀ S, Q T S → R T S) : P.Gives R :=
  Exists.imp (fun _ h => (h.and (tendsto_two_pow.eventually step)).mono
    fun _ h K hard S small => h.2 S (h.1 K hard S small)) h

theorem Gives.of_eventually (h : ∀ᶠ T in atTop, ∀ S, Q T S) : P.Gives Q :=
  Gives.imp (Q := fun _ _ => True) ⟨0, .of_forall fun _ _ _ _ _ => trivial⟩ (h.mono fun _ h S _ => h S)

/-- For large `N`, the noise has a bias of at least the constant `β`. -/
structure HasBias (P : SparseLPN) (β : ℝ) : Prop where
  pos : 0 < β
  le_one : β ≤ 1
  rate_le : ∀ᶠ N in atTop, P.rate N ≤ (1 - β) / 2

end WorstCaseLpn.SparseLPN
