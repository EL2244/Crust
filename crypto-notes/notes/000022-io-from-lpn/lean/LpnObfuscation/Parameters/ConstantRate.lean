import LpnObfuscation.Cipher.CircularSecurity
import LpnObfuscation.Cipher.ShallowDecryption
import LpnObfuscation.General.Hypothesis
import LpnObfuscation.Pads.NoiseForRank
import LpnObfuscation.Pads.TwoScales
import LpnObfuscation.Parameters.Settings
import Shared.LinearAlgebra.GrowthTactic

/-! # Choosing the parameters at a constant rate (Section 11)

All block sizes share the dimension `D = 2 ^ x`. The exponent `τ` of the rank and the depth of the cipher now grow with `x`,
and the setting grows with them. We take `ω ≈ x ^ 3` where the paper takes `x ^ 2`. This simplifies the estimates, and allows any
bias above `x ^ (-1 / 2)`. -/

noncomputable section
namespace LpnObfuscation
open Complexity Cryptography Filter
open Generic (Large Setting U E)

variable {κ c₀ x : ℕ}

/-- The setting for the dimension `2 ^ x` is `(x, logCube x)`. -/
def logCube (x : ℕ) : ℕ := (x.log2 + 1) * 3

theorem cube_le (x : ℕ) : x ^ 3 ≤ 2 ^ logCube x := by
  rw [logCube, pow_mul]; exact Nat.pow_le_pow_left Nat.lt_log2_self.le 3

theorem eventually_setting (c₀ : ℕ) : ∀ᶠ x in atTop, Setting c₀ x (logCube x) := by
  filter_upwards [show ∀ᶠ x : ℕ in atTop, 0 < x ∧ c₀ ^ 2 * ((x.log2 + 1) * 3 + 2) ≤ x ^ 3 ∧ 4 * c₀ ^ 2 * (x + 12) ^ 2 ≤ x ^ 3
    by growth] with x ⟨pos, room, deep⟩
  exact ⟨pos, by simp [logCube], room.trans (cube_le x), deep.trans (cube_le x)⟩

/-- **LPN at a constant rate meets the three demands,** at every scale `z ≥ x` whose tables have at most `x ^ e`
coordinates. -/
theorem hypothesis_of_constant_rate (large : Large κ c₀) (e : ℕ) :
    ∀ᶠ x in atTop, ∀ (G : GateSet) (μ : ℝ), Biased μ x → ∀ L ≤ 2 ^ (2 * x),
      LpnHardWith G (2 ^ x) (2 ^ (5 * x ^ e)) μ (L + 8 * x ^ e) →
      ∀ z ≥ x, U κ (logCube x) * z ≤ x ^ e → Quoted.Hypothesis G κ x (logCube x) z L := by
  filter_upwards [eventually_setting c₀, show ∀ᶠ x : ℕ in atTop, margin + 20 ≤ x ∧
    2 ^ margin * (16 * x * (x + 2) + 2) ≤ x ^ 3 ∧ 32 * x * x ^ e ≤ 2 ^ x.sqrt ∧ 8 * x ^ e ≤ 2 ^ (2 * x) ∧
    x.sqrt + 4 ≤ x ∧ (x.sqrt + 3) ^ 2 + 20 * x ≤ x ^ 2 by growth]
    with x setting ⟨hx, hτ, votes, long, depth, size⟩ G μ biased L hL lpn z hz short
  obtain ⟨y_le_u, u_le_n⟩ := scale_le large setting z
  have y_eq : (x + 1) * z = x * z + z := by ring
  have wide : x ^ 2 ≤ x * z := by rw [sq]; gcongr
  have hard {Q L' : ℕ} (hQ : Q ≤ 5 * x ^ e) (hL' : L' ≤ L + 8 * x ^ e) : LpnHardWith G (2 ^ x) (2 ^ Q) μ L' :=
    lpn.mono (two_pow_le hQ) hL'
  refine ⟨?pads, ?shallow, ?hint⟩
  case pads =>
    refine pads_of_two_scales large setting (Λ := 2 * x + 1) (f₀ := 1) (by omega) (hτ.trans (cube_le x)) (by omega)
      (by omega) fun f lo hi => ?_
    -- For blocks of `2 ^ f` entries the coins take `16 x f` steps.
    have steps : 16 * x * f ≤ 2 ^ x.sqrt := le_trans (by nlinarith) votes
    have pair := pair_of_walk (n := U κ (logCube x) * z) (L := L + 2 ^ logCube x * z + 1 + 1) (ζ := f + 1)
      (hard (by omega) le_rfl) biased le_rfl (by nlinarith) steps (by omega)
    refine (pair.mono ?_ (by positivity) le_rfl le_rfl).two_scales (by omega)
    calc (2 ^ x + 2) ^ (16 * x * f) ≤ (2 ^ (x + 2)) ^ (16 * x * f) :=
          Nat.pow_le_pow_left (by have := Nat.two_pow_pos x; rw [pow_add]; omega) _
      _ ≤ _ := by rw [← pow_mul]; exact two_pow_le (le_add_right (le_of_eq (by ring)))
  case shallow =>
    refine weakPrf_of_shallow_cipher (shallow_cipher_of_lpn (ρ := x.sqrt) (ℓ := 2 * x + 1) (hard (by omega) (by omega))
      le_rfl (by omega) (biased.decryptsWell (le_trans ?_ votes)) (by omega) (by omega)) (by omega)
    calc _ ≤ x * (32 * x ^ e) := Nat.mul_le_mul_left x (by omega)
      _ = _ := by ring
  case hint =>
    refine hint_of_circular_security <| circular_security_of_lpn (ρ := x + (2 * x + 1)) (hard (by omega) (by omega)) le_rfl
      (by omega) (biased.decryptsWell ?_)
    rw [pow_add 2 x]
    exact Nat.mul_le_mul Nat.lt_two_pow_self.le (by omega)

end LpnObfuscation
