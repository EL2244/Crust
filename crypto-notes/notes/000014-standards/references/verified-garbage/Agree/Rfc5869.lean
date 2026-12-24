import Agree.Rfc2104
import Standards.Rfc5869.Lemmas
import VerifiedGarbage.Spec.Hkdf

/-! RFC 5869. -/
namespace Agree.Rfc5869
open Standards Standards.Rfc5869 VG.Spec Agree.Rfc2104
variable {G : Hmac.HashFunction} {H : Hash} (same : Same G H)
include same

/-- Every salt and input within the limit of the hash function. -/
theorem extract (salt IKM : Bytes) (h) : Hkdf.extract G salt IKM = (HKDF_Extract H salt IKM h).toList :=
  hmac same ..

/-- `T(1) | … | T(n)` for every `n ≤ 255`. -/
theorem blocks (PRK info : Bytes) (h) (n hn) :
    Hkdf.blocks G PRK info n [] 1 = (T H PRK info h n hn).flatten.toList := by
  have := H.sizes
  have tail (k i : Nat) (e : i + 1 + k = n) : Hkdf.blocks G PRK info k (T H PRK info h n hn)[i].toList (i + 2) =
      (((T H PRK info h n hn).toList.map (·.toList)).drop (i + 1)).flatten := by
    induction k generalizing i with
    | zero => rw [List.drop_of_length_le (by simp; omega)]; rfl
    | succ k ih =>
      rw [List.drop_eq_getElem_cons (by simp; omega), Hkdf.blocks, hmac same _ _ (by simp; omega), ← getElem_T_succ,
        ih _ (by omega)]
      · simp
      · omega
  have : (T H PRK info h n hn).flatten.toList = ((T H PRK info h n hn).toList.map (·.toList)).flatten := by
    simp [Vector.flatten, Function.comp_def]; rfl
  cases n with
  | zero => rw [this]; rfl
  | succ n =>
    rw [this, ← List.drop_zero (l := List.map _ _), List.drop_eq_getElem_cons (by simp), List.flatten_cons,
      ← tail n 0 (by omega), Hkdf.blocks, hmac same _ _ (by simp; omega)]
    simp [getElem_T_zero]

/-- Every input that the text admits. The outside function also takes a `PRK` shorter than `HashLen`. -/
theorem expand (PRK info : Bytes) (L : Nat) (hL h) :
    Hkdf.expand G H.L PRK info L = some (HKDF_Expand H PRK info L hL h).toList := by
  have := H.sizes
  rw [Hkdf.expand, if_no (by omega), show L + H.L - 1 = L + (H.L - 1) by omega, blocks same PRK info h]; rfl

omit same in
/-- The outside function refuses exactly the lengths that the text excludes. -/
theorem expand_none (PRK info : Bytes) (L : Nat) : Hkdf.expand G H.L PRK info L = none ↔ ¬ L ≤ 255 * H.L := by
  simp [Hkdf.expand]

end Agree.Rfc5869
