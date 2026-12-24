import ThreeXors.Background.Translation.IndexingBitStrings
import ThreeXors.Statements.LocalGenerators
import ThreeXors.ThreeObjects.InvertingToDistinguishing.BinaryPositionsAndSelection
import ThreeXors.ThreeObjects.InvertingToDistinguishing.KeysAndSamples

/-! # Reading a string as a key

The working definitions number the bits of a key from 0 to 2^u - 1, while Section 15 indexes them by strings of u bits.
Binary notation identifies the two (`positionEquiv`), so that a uniform string is a uniform key (`keyOfString_uniform`).
Such changes of notation, for the key or for the public index, do not affect pseudorandomness
(`pseudorandom_in_other_notation`).

The file also has the elementary inequalities by which subexponential sizes absorb the losses of the reductions in
Corollaries 15.5 and 16.7. -/

open scoped Classical

noncomputable section
namespace KeySearch
open Pke CellTable LocalSamples
variable {u : ℕ}

/-! ## Keys as strings -/

/-- Every string of u bits is the binary notation of exactly one number below 2^u. -/
theorem binaryDigits_bijective : Function.Bijective (binaryDigits (u := u)) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun j j' same => Fin.ext ?_, by simp⟩
  rw [← binaryValue_binaryDigits j, ← binaryValue_binaryDigits j', same]

/-- Binary notation, as a bijection from the numbers below 2^u to the positions of Definition 15.1. -/
def positionEquiv (u : ℕ) : Fin (2 ^ u) ≃ V u := Equiv.ofBijective binaryDigits binaryDigits_bijective

/-- Looking up a position in a string of 2^u bits gives the bit with the corresponding number. -/
theorem bitAtBinary_eq (K : V (2 ^ u)) (a : V u) : bitAtBinary K a = K ((positionEquiv u).symm a) := by
  obtain ⟨j, rfl⟩ := (positionEquiv u).surjective a
  rw [Equiv.symm_apply_apply]
  exact bitAtBinary_binaryDigits K j

/-- A string of 2^u bits, read as a map from positions to bits. -/
def keyOfString (K : V (2 ^ u)) : Key u := fun a => K ((positionEquiv u).symm a)

/-- A uniform string gives a uniform key. -/
theorem keyOfString_uniform : law (keyOfString (u := u)) = unif _ :=
  law_restrict (Ω := F2) (positionEquiv u).symm.injective

/-- A generator G with a public index stays pseudorandom when its index and its key are written in another way, as long
as rewriting the index costs no gates. -/
theorem pseudorandom_in_other_notation {I I' K K' : Type} [Bits I] [Bits I']
    [Finite I] [Nonempty I] [Finite I'] [Nonempty I'] [Finite K] [Nonempty K] [Finite K'] [Nonempty K']
    {M s : ℕ} {ε : ℝ} {G : I → K → V M} (pseudorandom : Pseudorandom s ε fun ω : I × K => (ω.1, G ω.1 ω.2))
    (index : I' ≃ I) (key : K' ≃ K) (free : IsProj index.symm) :
    Pseudorandom s ε fun ω : I' × K' => (ω.1, G (index ω.1) (key ω.2)) := by
  have newSeed := pseudorandom.comp_key (law_bijective (index.prodCongr key).bijective)
  simpa using newSeed.map_proj (f := fun p : I × V M => (index.symm p.1, p.2)) (by fun_prop)
    (law_bijective (index.symm.prodCongr (.refl _)).bijective)

/-! ## Growth -/

/-- An explicit point from which a power of the key length 2^u exceeds a polynomial in u. -/
theorem fourth_power_le_two_pow {u : ℕ} (h : 600 ≤ u) : 1024 * u ^ 4 ≤ 2 ^ (u / 8) := by
  have : u / 64 < 2 ^ (u / 64) := Nat.lt_two_pow_self
  calc 1024 * u ^ 4 ≤ 1024 * (64 * 2 ^ (u / 64)) ^ 4 := by gcongr; omega
    _ = 2 ^ (4 * (u / 64) + 34) := by ring
    _ ≤ 2 ^ (u / 8) := Nat.pow_le_pow_right two_pos (by omega)

end KeySearch

namespace LongLabels

/-- Rounding y down to a multiple of F ≤ y loses at most a factor of 2. This is y ≤ 2Fz, for z = ⌊y/F⌋, in the proof of
Corollary 16.7. -/
theorem div_hi {y F : ℕ} (F0 : 0 < F) (h : F ≤ y) : y ≤ 2 * F * (y / F) :=
  calc y ≤ F * (y / F + 1) := (Nat.lt_mul_div_succ y F0).le
    _ ≤ F * (y / F + y / F) := by gcongr; exact Nat.div_pos h F0
    _ = 2 * F * (y / F) := by ring

/-- For large z, the number 2^⌊z/s⌋ dominates any constant multiple of its square root and of z. This bounds the
logarithm of the size in the subexponential case of Corollaries 15.5 and 16.7. -/
theorem grow (E G s : ℕ) (s0 : 0 < s) : ∃ N, ∀ z ≥ N, E * (2 ^ (z / s / 2) + G * z) ≤ 2 ^ (z / s) := by
  refine ⟨E * (1 + 2 * G * s) * 2 * s, fun z large => ?_⟩
  -- The square root exceeds any constant, and it is at least z/(2s).
  set root := 2 ^ (z / s / 2) with hroot
  have : E * (1 + 2 * G * s) * 2 ≤ z / s := (Nat.le_div_iff_mul_le s0).2 large
  have : z / s / 2 < root := Nat.lt_two_pow_self
  have z_le : z ≤ s * (2 * root) := (Nat.lt_mul_div_succ z s0).le.trans (Nat.mul_le_mul_left s (by omega))
  calc E * (root + G * z) ≤ E * (root + G * (s * (2 * root))) := by gcongr
    _ = E * (1 + 2 * G * s) * root := by ring
    _ ≤ root * root := by gcongr; omega
    _ ≤ 2 ^ (z / s) := by rw [hroot, ← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)

end LongLabels
