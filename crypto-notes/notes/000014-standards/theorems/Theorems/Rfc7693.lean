import Standards.Rfc7693.Lemmas
import Standards.Rfc7693.Requirements
import Theorems.Basic
import Theorems.Fips180

/-! The constants of RFC 7693 from their derivations, and its tables. -/
namespace Standards.Rfc7693

theorem BLAKE2b.IV_eq_SHA512 : BLAKE2b.IV = Fips180.SHA512.H0 := rfl
theorem BLAKE2s.IV_eq_SHA256 : BLAKE2s.IV = Fips180.SHA256.H0 := rfl

/-- `prime(i + 1)` is `Nat.nth Nat.Prime i`. -/
theorem IV_eq (i : Fin 8) :
    BLAKE2b.IV[i].toNat = ⌊2 ^ BLAKE2b.w * Int.fract √(Nat.nth Nat.Prime i)⌋₊ ∧
    BLAKE2s.IV[i].toNat = ⌊2 ^ BLAKE2s.w * Int.fract √(Nat.nth Nat.Prime i)⌋₊ :=
  ⟨Fips180.SHA512.H0_eq i, Fips180.SHA256.H0_eq i⟩

/-- The length of any input fits in the offset counter. -/
theorem inputBytes_eq : BLAKE2b.inputBytes = 2 ^ (2 * BLAKE2b.w) ∧ BLAKE2s.inputBytes = 2 ^ (2 * BLAKE2s.w) :=
  ⟨rfl, rfl⟩

/-- The offsets of the last two blocks do not always fit. -/
theorem offset_overflow : @Ranges BLAKE2s (2 ^ 64 - 1) 1 32 ∧ ¬2 ^ 64 - 1 + BLAKE2s.bb < 2 ^ (2 * BLAKE2s.w) ∧
    (@dd BLAKE2s 1 (2 ^ 64 - 1) - 2 + 1) * BLAKE2s.bb = 2 ^ (2 * BLAKE2s.w) := by
  decide

theorem dd_eq [Flavor] (kk ll : ℕ) (h : ¬(kk = 0 ∧ ll = 0)) : dd kk ll = ⌈(kk / bb : ℚ)⌉₊ + ⌈(ll / bb : ℚ)⌉₊ := by
  rw [dd, if_no h, ceilDiv_eq, ceilDiv_eq]

theorem blocks_empty [Flavor] : (blocks [] []).toList = [.replicate bb 0] := by
  refine List.ext_getElem (Vector.length_toList.trans (by simp [dd])) fun i h h' => ?_
  obtain rfl : i = 0 := by simpa using h'
  rw [Vector.getElem_toList, getElem_blocks]
  ext; simp [blockAt, pad]

theorem blocks_permitted [Flavor] (key data : Bytes) : PermittedBlocks (blocks key data) data.length key.length := by
  refine ⟨rfl, fun i h => ?_⟩
  have e := length_pad key
  simp only [Fin.getElem_fin, Vector.getElem_flatten, getElem_blocks, blockAt, Vector.getElem_ofFn, Nat.div_add_mod]
  rcases h with h | h
  · rw [List.getElem?_append_left (by omega), pad, List.getElem?_append_right h.1, List.getElem?_replicate]
    split <;> rfl
  · rw [List.getElem?_eq_none (by simp only [List.length_append]; omega)]; rfl

/-- The identifiers lie under `x`, with the suffixes and digest sizes of the table. -/
theorem identifiers : let x := [1, 3, 6, 1, 4, 1, 1722, 12, 2]
    [id_blake2b160, id_blake2b256, id_blake2b384, id_blake2b512,
      id_blake2s128, id_blake2s160, id_blake2s224, id_blake2s256].map (fun (oid, H) => (oid, H.L)) =
    [(x ++ [1, 5], 20), (x ++ [1, 8], 32), (x ++ [1, 12], 48), (x ++ [1, 16], 64),
      (x ++ [2, 4], 16), (x ++ [2, 5], 20), (x ++ [2, 7], 28), (x ++ [2, 8], 32)] := rfl

end Standards.Rfc7693
