import Standards.Basic.Lemmas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Data.Int.Interval
import Mathlib.Data.Rat.Floor
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Ring

/-! What the shared definitions compute, in the terms that the documents print. -/
namespace Standards
variable {α : Type} {n : Nat}

/-! ## Integers -/

/-- `m mod n` is the one `r` with `0 ≤ r < n` such that `m - r` is a multiple of `n`. -/
theorem mod_eq_iff (m : ℤ) (n : ℕ) [NeZero n] (r : Fin n) : m mod n = r ↔ (n : ℤ) ∣ m - r := by
  have hn : (0 : ℤ) < n := by have := NeZero.pos n; omega
  have h0 := Int.emod_nonneg m hn.ne'
  have hr : (r : ℤ) % n = r := Int.emod_eq_of_lt (by omega) (by omega)
  rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero, hr, Fin.ext_iff, val_mod]; omega

theorem coe_mod (m : ℤ) (n : ℕ) [NeZero n] : ((m mod n : Fin n) : ℤ) = m % n :=
  Int.toNat_of_nonneg (Int.emod_nonneg m (by have := NeZero.pos n; omega))

theorem ceilDiv_eq (m n : ℕ) [NeZero n] : ceilDiv m n = ⌈(m / n : ℚ)⌉₊ := by
  have hn := NeZero.pos n
  have h1 := Nat.div_add_mod (m + (n - 1)) n
  have h2 := Nat.mod_lt (m + (n - 1)) hn
  apply le_antisymm
  · rw [ceilDiv, Nat.div_le_iff_le_mul_add_pred hn]
    have : (m : ℚ) ≤ n * ⌈(m / n : ℚ)⌉₊ := by
      rw [← div_le_iff₀' (by exact_mod_cast hn)]; exact Nat.le_ceil _
    have : m ≤ n * ⌈(m / n : ℚ)⌉₊ := by exact_mod_cast this
    omega
  · rw [Nat.ceil_le, div_le_iff₀' (by exact_mod_cast hn)]
    exact_mod_cast (show m ≤ n * ceilDiv m n by unfold ceilDiv; omega)

/-- The list holds the integers of the closed interval, in increasing order. -/
theorem fromTo_spec (a b : ℤ) :
    (fromTo a b).toFinset = Finset.Icc a b ∧ (fromTo a b).Pairwise (· < ·) := by
  refine ⟨?_, List.pairwise_map.2 (List.pairwise_lt_range.imp (by omega))⟩
  ext i; simp [fromTo]
  exact ⟨by rintro ⟨j, h, rfl⟩; omega, fun h => ⟨(i - a).toNat, by omega⟩⟩

theorem fromTo_append {a b c : ℤ} (h : a ≤ b + 1) (h' : b ≤ c) :
    fromTo a c = fromTo a b ++ fromTo (b + 1) c := by
  have : (c + 1 - a).toNat = (b + 1 - a).toNat + (c + 1 - (b + 1)).toNat := by omega
  simp only [fromTo, this, List.range_add, List.map_append, List.map_map]
  congr 2; funext i; simp; omega

/-! ## Parts of strings -/

@[simp] theorem getElem_block (r : ℕ) (X : List α) (i) (j : ℕ) (h : j < r) :
    (block r X i)[j] = X[r * i + j]'(by
      have := Nat.mul_le_mul_left r i.isLt; have := Nat.mul_div_le X.length r
      simp [Nat.mul_succ] at *; omega) := by simp [block]

theorem flatten_take (r : ℕ) (X : List α) (k : ℕ) :
    ((List.range k).flatMap fun i => (X.drop (r * i)).take r) = X.take (r * k) := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.range_succ, ih, Nat.mul_succ, List.take_add]

/-- The blocks, joined, give the string up to the end of its last whole block. -/
theorem flatten_blocks (r : ℕ) (X : List α) :
    ((List.finRange _).flatMap fun i => (block r X i).toList) = X.take (r * (X.length / r)) := by
  rw [← flatten_take, ← List.map_coe_finRange_eq_range, List.flatMap_map]; rfl

theorem getElem_xor_bytes (X Y : Vector Byte n) (i : ℕ) (h : i < n) : (X ^^^ Y)[i] = X[i] ^^^ Y[i] :=
  Vector.getElem_zipWith ..

/-! ## Numbers, bits and bytes -/

private theorem foldr_eq_sum (f : α → ℕ) (B : ℕ) (X : List α) :
    X.foldr (fun b n => f b + B * n) 0 = ∑ i : Fin X.length, f X[i] * B ^ i.val := by
  induction X with
  | nil => simp
  | cons a X ih =>
    simp only [List.foldr_cons, ih, List.length_cons, Fin.sum_univ_succ, Finset.mul_sum]
    simp; exact Finset.sum_congr rfl fun _ _ => by ring

private theorem sum_reverse (f : α → ℕ) (B : ℕ) (X : List α) :
    ∑ i : Fin X.reverse.length, f X.reverse[i] * B ^ i.val =
      ∑ i : Fin X.length, f X[i] * B ^ (X.length - 1 - i) := by
  refine Fintype.sum_equiv ((finCongr (by simp)).trans Fin.revPerm) _ _ fun i => ?_
  have := i.isLt
  simp at this ⊢
  congr 3 <;> omega

theorem natOfBitsLsb_eq (X : Bits) : natOfBitsLsb X = ∑ i : Fin X.length, X[i].toNat * 2 ^ i.val :=
  foldr_eq_sum ..

theorem natOfBitsMsb_eq (X : Bits) :
    natOfBitsMsb X = ∑ i : Fin X.length, X[i].toNat * 2 ^ (X.length - 1 - i) :=
  (foldr_eq_sum ..).trans (sum_reverse ..)

theorem natOfBytesLE_eq (X : Bytes) : natOfBytesLE X = ∑ i : Fin X.length, X[i].toNat * 256 ^ i.val :=
  foldr_eq_sum ..

theorem natOfBytesBE_eq (X : Bytes) :
    natOfBytesBE X = ∑ i : Fin X.length, X[i].toNat * 256 ^ (X.length - 1 - i) :=
  (foldr_eq_sum ..).trans (sum_reverse ..)

theorem natOfBitsMsb_bitsMsb (x : BitVec n) : natOfBitsMsb (bitsMsb x) = x.toNat := by
  simp [natOfBitsMsb, bitsMsb, natOfBitsLsb_bitsLsb]

theorem bitsLsb_natOfBitsLsb (X : Vector Bool n) : bitsLsb (.ofNat n (natOfBitsLsb X)) = X := by
  ext i h; simp [bitsLsb, BitVec.getElem_eq_testBit_toNat, testBit_natOfBitsLsb]

theorem bitsMsb_natOfBitsMsb (X : Vector Bool n) : bitsMsb (.ofNat n (natOfBitsMsb X)) = X := by
  rw [bitsMsb, natOfBitsMsb, ← Vector.toList_reverse, bitsLsb_natOfBitsLsb, Vector.reverse_reverse]

theorem getElem?_bitsOfBytesLsb (X : Bytes) (i : ℕ) :
    (bitsOfBytesLsb X)[i]? = X[i / 8]?.map (·.getLsbD (i % 8)) := by
  induction X generalizing i with
  | nil => simp [bitsOfBytesLsb]
  | cons a X ih =>
    rw [bitsOfBytesLsb, List.flatMap_cons, List.getElem?_append]
    split
    · next h => simp at h; simp [bitsLsb, h, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
    · next h =>
      simp at h
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
      simpa [bitsOfBytesLsb] using ih j

theorem reverse_bitsOfBytesMsb (X : Bytes) : (bitsOfBytesMsb X).reverse = bitsOfBytesLsb X.reverse := by
  simp [bitsOfBytesMsb, bitsOfBytesLsb, bitsMsb, List.reverse_flatMap, Function.comp_def]

theorem natOfBitsLsb_bitsOfBytesLsb (X : Bytes) : natOfBitsLsb (bitsOfBytesLsb X) = natOfBytesLE X := by
  induction X with
  | nil => rfl
  | cons a X ih =>
    rw [bitsOfBytesLsb, List.flatMap_cons, natOfBitsLsb_append, natOfBitsLsb_bitsLsb, ← bitsOfBytesLsb, ih]
    simp [natOfBytesLE]

theorem natOfBytesLE_bytesLE (x : BitVec (8 * n)) : natOfBytesLE (bytesLE x) = x.toNat := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [← natOfBitsLsb_bitsOfBytesLsb, testBit_natOfBitsLsb, getElem?_bitsOfBytesLsb, BitVec.testBit_toNat]
  by_cases h : i / 8 < n <;> simp [bytesLE, h, Nat.mod_lt, Nat.div_add_mod]
  exact x.getLsbD_of_ge i (by omega)

theorem natOfBytesBE_bytesBE (x : BitVec (8 * n)) : natOfBytesBE (bytesBE x) = x.toNat := by
  simp [natOfBytesBE, bytesBE, natOfBytesLE_bytesLE]

theorem bitsOfBytesLsb_injective : Function.Injective bitsOfBytesLsb := by
  intro X Y h
  have len := congrArg List.length h
  induction X generalizing Y with
  | nil => cases Y <;> simp_all [bitsOfBytesLsb]
  | cons a X ih =>
    cases Y with
    | nil => simp [bitsOfBytesLsb] at len
    | cons c Y =>
      obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
      have := congrArg natOfBitsLsb h1
      rw [natOfBitsLsb_bitsLsb, natOfBitsLsb_bitsLsb] at this
      rw [BitVec.eq_of_toNat_eq this, ih h2 (congrArg _ h2)]

theorem bitsOfBytesMsb_injective : Function.Injective bitsOfBytesMsb := fun X Y h =>
  List.reverse_injective (bitsOfBytesLsb_injective (by simp only [← reverse_bitsOfBytesMsb, h]))

end Standards
