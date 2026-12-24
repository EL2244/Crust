import LpnObfuscation.Cipher.CircularSecurity
import LpnObfuscation.Cipher.ShallowDecryption
import LpnObfuscation.General.Hypothesis
import LpnObfuscation.Pads.LpnMatrix
import LpnObfuscation.Pads.TwoScales
import LpnObfuscation.Parameters.Growth
import LpnObfuscation.Parameters.Settings

/-! # Choosing the parameters at the rate `D ^ (-1 / q)` (Section 11)

For blocks of `2 ^ f` entries we take the dimension `D = 2 ^ (q (f + 1))`. So the rank is a fixed power `τ = q` of the
block size, the cipher has constant depth, and one setting is good for all security parameters. More noise only makes `q`
larger. -/

noncomputable section
namespace LpnObfuscation
open Complexity Cryptography Filter
open Generic (Large Setting U E)

/-- The cipher takes `2 ^ ρ = 16 U` pairs of votes, while `U` has to be large compared with the depth of the cipher. This is no
vicious circle, because the depth is only logarithmic in the number of votes. -/
theorem exists_setting (κ c₀ q least : ℕ) : ∃ j ρ, 2 ^ ρ = 16 * U κ j ∧ Setting c₀ (ρ + 3 * q + 3) j ∧ least ≤ 2 ^ j := by
  have deep (e : ℕ) := eventually_le_two_pow fun j => 4 * c₀ ^ 2 * (j * e + 4 + 3 * q + 3 + 12) ^ 2
  obtain ⟨j, pos, room, deep, hj⟩ := Eventually.exists <| (eventually_gt_atTop 0).and <|
    (eventually_le_two_pow fun j => c₀ ^ 2 * (j + 2)).and <| (deep (E κ)).and (eventually_le_two_pow fun _ => least)
  exact ⟨j, j * E κ + 4, by rw [U, pow_add, pow_mul]; omega, ⟨by omega, pos, room, deep⟩, hj⟩

/-- **LPN at an inverse-polynomial rate meets the three demands,** at all large scales `z` and with a loss of `O(z)` levels.
It is used at the dimensions `2 ^ (q ζ)` for `ζ ≥ z`. -/
theorem hypothesis_of_low_rate {κ c₀ : ℕ} (large : Large κ c₀) (q : ℕ) :
    ∃ W j C loss, Setting c₀ W j ∧ ∀ᶠ z in atTop, ∀ G : GateSet, ∀ L ≤ 2 ^ z,
      (∀ ζ ≥ z, ∃ μ ∈ Set.Icc (0 : ℝ) (1 / 2 ^ ζ), LpnHardWith G (2 ^ (q * ζ)) (2 ^ (C * ζ)) μ (L + loss * z)) →
      Quoted.Hypothesis G κ W j z L := by
  obtain ⟨j, ρ, votes, setting, hτ⟩ := exists_setting κ c₀ q (2 ^ margin * (q + 2))
  have long (U : ℕ) := eventually_le_two_pow fun z => 8 * (U * z)
  refine ⟨_, j, 5 * U κ j, (3 * q + 8) * U κ j, setting, ?_⟩
  filter_upwards [eventually_ge_atTop (margin + ρ + q + (ρ + 3) ^ 2 + 9), long (U κ j)] with z hz long G L hL lpn
  choose! μ rate lpn using lpn
  obtain ⟨y_le_u, u_le_n⟩ := scale_le large setting z
  have w_eq : (ρ + 3 * q + 3) * z = ρ * z + 3 * (q * z) + 3 * z := by ring
  have y_eq : (ρ + 3 * q + 3 + 1) * z = ρ * z + 3 * (q * z) + 4 * z := by ring
  have hard (ζ : ℕ) (hζ : z ≤ ζ) {Q L' : ℕ} (hQ : Q ≤ 5 * (U κ j * z))
      (hL' : L' ≤ L + q * (3 * (U κ j * z)) + 8 * (U κ j * z)) : LpnHardWith G (2 ^ (q * ζ)) (2 ^ Q) (μ ζ) L' :=
    (lpn ζ hζ).mono (two_pow_le (hQ.trans (by rw [mul_assoc]; gcongr))) (hL'.trans_eq (by ring))
  have correct {ρ T : ℕ} (enough : T ≤ (z - 2) * 2 ^ ρ) : DecryptsWell (μ z) ρ T :=
    decryptsWell_of_low_rate (rate z le_rfl).1 ((rate z le_rfl).2.trans (inv_two_pow_le (by omega))) enough
  refine ⟨?pads, ?shallow, ?hint⟩
  case pads =>
    refine pads_of_two_scales large setting (Λ := z + 1) (f₀ := z) (by omega) hτ (by omega) (by omega) fun f lo hi => ?_
    obtain ⟨nonneg, rate⟩ := rate (f + 1) (by omega)
    have := Nat.mul_le_mul_left q (show f + 1 ≤ 3 * (U κ j * z) by omega)
    have pair := pair_of_lpn (n := U κ j * z) (L := L + 2 ^ j * z + 1 + 1) (hard (f + 1) (by omega) (by omega) le_rfl) nonneg
      (by simpa using rate.trans (inv_two_pow_le (Nat.zero_le _))) le_rfl (by omega)
    exact (pair.mono (two_pow_le (by rw [mul_add_one]; omega)) nonneg rate le_rfl).two_scales (by omega)
  case shallow =>
    refine weakPrf_of_shallow_cipher (shallow_cipher_of_lpn (ρ := ρ) (ℓ := z + 1) (hard z le_rfl (by omega) (by omega))
      le_rfl (by omega) (correct ?_) (by omega) (by omega)) (by omega)
    calc _ ≤ 8 * (U κ j * z) := by omega
      _ ≤ 8 * (U κ j * (2 * (z - 2))) := by gcongr; omega
      _ = _ := by rw [votes]; ring
  case hint =>
    exact hint_of_circular_security <| circular_security_of_lpn (ρ := z + 1) (hard z le_rfl (by omega) (by omega)) le_rfl
      (by omega) (correct (le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))))

end LpnObfuscation
