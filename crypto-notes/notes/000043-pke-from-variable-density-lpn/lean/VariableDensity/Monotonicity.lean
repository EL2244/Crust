import Shared.Cryptography.Monotonic
import Shared.Cryptography.Noise.Reductions
import Shared.LinearAlgebra.Logb
import Shared.Probability.Part
import VariableDensity.Definitions

/-! # Every notion of security with a parameter `2 ^ L` remains true when `L` is decreased

The attacker then has fewer gates and fewer samples, and it is allowed a larger advantage. -/

noncomputable section
namespace VariableDensity
open Complexity Cryptography

variable {w D N h m m' S : ℕ} {L L' η ε : ℝ}

/-! ## Sizes -/

theorem le_size_iff : S ≤ size L ↔ (S : ℝ) ≤ 2 ^ L := Nat.le_floor_iff (Real.rpow_nonneg zero_le_two L)

theorem size_le (L : ℝ) : (size L : ℝ) ≤ 2 ^ L := le_size_iff.1 le_rfl

theorem size_mono (le : L' ≤ L) : size L' ≤ size L := Nat.floor_le_floor (by simpa using le)

theorem size_le_two_pow (le : L ≤ D) : size L ≤ 2 ^ D :=
  Nat.floor_le_of_le (by simpa using Real.rpow_le_rpow_of_exponent_le one_le_two le)

theorem one_le_size (nonneg : 0 ≤ L) : 1 ≤ size L := le_size_iff.2 (by simpa using Real.one_le_rpow one_le_two nonneg)

theorem size_sub_mul_le (le : N ≤ (2 : ℝ) ^ L') : size (L - L') * N ≤ size L := le_size_iff.2 <| by
  grw [Nat.cast_mul, size_le, le, ← Real.rpow_add two_pos, sub_add_cancel]

/-! ## Fewer samples -/

theorem fewer_samples (all : samples w D m ≈[S, ε] unif _) (le : m' ≤ m) : samples w D m' ≈[S, ε] unif _ := by
  have first := all.map_proj (f := fun z i => z (Fin.castLE le i)) (by fun_prop)
  rw [unif_map, law_restrict (Fin.castLE_injective le)] at first
  convert first using 1
  exact Law.bind_congr _ fun k => (law_comp (law_restrict (Fin.castLE_injective le)) fun x i => (x i, F k (x i))).symm

theorem fewer_equations (all : (sparseSecretLPN N h η m).DecisionHard S ε) (le : m' ≤ m) :
    (sparseSecretLPN N h η m').DecisionHard S ε := by
  have noise : (bernoulliBits (Fin m) η).map (· ∘ Fin.castLE le) = bernoulliBits (Fin m') η :=
    Law.pi_map_comp (fun _ => bernoulliBit η) (Fin.castLE_injective le)
  simpa only [sparseSecretLPN, NoisyEquations.restrict, noise, unif_map,
    Noise.law_submatrix (Fin.castLE_injective le) Function.injective_id] using all.restrict (Fin.castLE_injective le)

/-! ## A smaller exponent -/

theorem IsPseudorandom.mono (secure : IsPseudorandom w D L) (le : L' ≤ L) : IsPseudorandom w D L' :=
  (fewer_samples secure (size_mono le)).mono (size_mono le) (by simpa using le)

theorem LPNIsHard.mono (secure : LPNIsHard N h η L) (le : L' ≤ L) : LPNIsHard N h η L' :=
  (fewer_equations secure (size_mono le)).mono (size_mono le) (by simpa using le)

theorem SchemeIsSecure.mono (secure : SchemeIsSecure N L) (le : L' ≤ L) : SchemeIsSecure N L' :=
  Encryption.Hides.mono secure (size_mono le) (by simpa using le)

end VariableDensity
