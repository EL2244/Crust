import ThreeXors.PublicKeys.CircuitFamilies.EncodingsFromLocalGenerator
import ThreeXors.PublicKeys.CircuitFamilies.ParametersOfNoiseSystem
import ThreeXors.PublicKeys.CircuitFamilies.PathHidingFromCompression
import ThreeXors.PublicKeys.CircuitFamilies.ShortEncodingsFromNoise

/-! # Encodings from two scales

The argument of Section 29.4 for encodings that are given by circuits. Compression has to save a large power of the
length of the generator's seed, which one scale cannot do. So the hypotheses are used at two: the smaller gives the
generator, and the larger gives the noise system and hence compression. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 1024
namespace Pke.WeakPrfs.Lin
open Filter Notions Pke.Keys Pke.BiasedNoise Pke.IndependentFactors Pke.Split Pke.LookupMatrices

/-- The generator comes from the scale m, and the noise system from the scale 15 U m, where tables at the scale z have
U z coordinates. The saving then exceeds every overhead. -/
theorem three_objects_give_encodings : ThreeObjectsGiveEncodings := by
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  -- Theorem 14.12 asks for a margin `k'`. Choose a setting whose saving provides it.
  obtain ⟨k', encode⟩ := Obf.hasEncodings_of_compression 40
  obtain ⟨k, hk⟩ : ∃ k, k = k' + 1 := ⟨_, rfl⟩
  obtain ⟨E, Epos, atScale⟩ := noise_system_circuits_at_scale
  refine ⟨E, Epos, fun x => ?_⟩
  obtain ⟨j₀, atScale⟩ := atScale k x
  refine ⟨j₀, fun j hj g g2 gg => ?_⟩
  obtain ⟨P, ℓ, Y, J, z₀, hY, ratio, atScale⟩ := atScale j hj g g2 gg
  have hU := Nat.two_pow_pos (E * j)
  generalize 2 ^ (E * j) = U at *
  have ev : ∀ᶠ z : ℕ in atTop, 2 * (U * z) + 2 ≤ 2 ^ z := by growth
  obtain ⟨z₁, ev⟩ := eventually_atTop.1 ev
  refine ⟨15 * U, Y, k' * (2 * (U * (15 * U))), 24 * (k * (1 + 2 * (U * (15 * U))) + J * (15 * U)), z₀ + z₁ + 1,
    by omega, hY, fun m hm β h => ?_⟩
  rw [mul_assoc 24] at h
  -- The larger scale is `z`, and both scales are used at one level `L`.
  obtain ⟨z, hz⟩ : ∃ z, z = 15 * U * m := ⟨_, rfl⟩
  have mz : m ≤ z := hz ▸ Nat.le_mul_of_pos_left _ (by omega)
  have eL : (k * (1 + 2 * (U * (15 * U))) + J * (15 * U)) * (β + m) =
    k * (β + m + 2 * (U * z)) + J * z + (k * (2 * (U * (15 * U))) + J * (15 * U)) * β := by rw [hz]; ring
  generalize (k * (1 + 2 * (U * (15 * U))) + J * (15 * U)) * (β + m) = L at *
  have J₁ : J * z ≤ L := by omega
  have run (y : ℕ) (lo : m ≤ y) (hi : y ≤ 15 * U * m) (hy : J * y ≤ L) :=
    let ⟨a, ⟨_, le, b⟩, c⟩ := h y lo hi
    atScale y (by omega) L hy (hasPads_mono a (by omega)) (b.deep le) c
  -- Take the noise system at the scale `z` and the generator at the scale `m`.
  obtain ⟨noise, -⟩ := run z mz hz.le J₁
  obtain ⟨-, n, c, G, size, step⟩ := run m le_rfl (mz.trans hz.le) ((Nat.mul_le_mul_left J mz).trans J₁)
  have room : β + m + k' * (2 * (U * z)) ≤ L := by
    have : k * (β + m + 2 * (U * z)) = β + m + k' * (2 * (U * z)) + (k' * (β + m) + 2 * (U * z)) := by rw [hk]; ring
    omega
  -- The noise system gives compression, and Theorem 14.12 gives the encodings.
  have := encode (T := 2 ^ m) (S' := 2 ^ β) noise.hasTexts step ?_ ?_
  · refine this.mono le_rfl (le_of_eq (congrArg (2 ^ ·) (by rw [hz]; ring))) le_rfl ?_
    unfold lv
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast (pow_add ..).ge.trans (pow (by omega))
  -- The margin: apart from the cost of the bias, each small parameter is at most 2^z.
  · have um : 0 < U * m := Nat.mul_pos hU (by omega)
    have a := ev z (by omega)
    have a' := pow mz
    have b : 2 ^ (5 * (U * m + 2)) ≤ 2 ^ z := pow (by rw [hz, mul_assoc]; omega)
    have d := pow (show z ≤ 6 * (P * z) + z by omega)
    have e := pow (show 6 * (P * z) ≤ 6 * (P * z) + z by omega)
    have s : 2 ^ m + 2 * (U * z) + n + c + 2 ^ (6 * (P * z)) + 2 ≤ 2 ^ (6 * (P * z) + z + 2) := by
      rw [pow_add _ _ 2]; omega
    refine (Nat.pow_le_pow_left s k').trans ?_
    rw [← pow_mul]
    refine pow (le_trans ?_ (Nat.mul_le_mul_right z ratio))
    rw [show 14 * k * (P + 1) * z = (14 * (P * z) + 14 * z) * k by ring]
    exact Nat.mul_le_mul (by omega) (by omega)
  -- The level `L` covers the size of the reduction.
  · refine le_trans ?_ (pow room)
    have := Nat.two_pow_pos β
    have := pow (show β + 1 ≤ β + m by omega)
    rw [pow_succ] at this
    rw [pow_add 2 (β + m)]
    exact Nat.mul_le_mul_right _ (by omega)

-- Another paper uses this short name.
alias engineIo := three_objects_give_encodings

end Pke.WeakPrfs.Lin
