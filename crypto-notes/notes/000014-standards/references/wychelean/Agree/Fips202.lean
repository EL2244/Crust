import Agree.Fips202.Permutation
import Wychelean.Hashes.SHA3.Basic

/-! FIPS 202, sections 4 to 6. The outside specification has width 1600, and the first bit of a string is the least
significant of a `BitVec`. -/
namespace Agree.Fips202
open Standards Standards.Fips202
open Wychelean.Hashes

variable {n : Nat}

theorem bitsLsb_append {m} (x : BitVec m) (y : BitVec n) :
    (bitsLsb (x ++ y)).toList = (bitsLsb y).toList ++ (bitsLsb x).toList :=
  List.ext_getElem (by simp; omega) fun i _ _ => by simp [List.getElem_append, BitVec.getElem_append]

/-- Algorithm 9, for every `x > 0` and `m`. -/
theorem pad (x m : Nat) [NeZero x] : (bitsLsb (SHA3.Internal.«pad10*1» x m)).toList = pad10s1 x m := by
  have zero (k) : bitsLsb (0 : BitVec k) = zeros k := by ext; simp
  simp only [SHA3.Internal.«pad10*1», bitsLsb_append, zero, pad10s1, List.append_assoc]; rfl

/-! ## The sponge, over any two functions that agree -/

section
variable {f : BitVec 1600 → BitVec 1600} {F : Vector Bool 1600 → Vector Bool 1600}
  (hf : ∀ S, bitsLsb (f S) = F (bitsLsb S))
include hf

/-- Algorithm 8, steps 1 to 6, for every rate and message. -/
theorem sponge_absorb (r) [NeZero r] (hr : r < 1600) (N : BitVec n) :
    bitsLsb (SHA3.Internal.absorb f r N) = absorb F r hr (bitsLsb N ++ pad10s1 r n) := by
  have cast {m k} (e : m = k) (g : Vector Bool 1600 → Fin k → Vector Bool 1600) (S) :
      (List.finRange k).foldl g S = (List.finRange m).foldl (fun S i => g S (i.cast e)) S := by subst e; rfl
  rw [← pad, ← bitsLsb_append, Standards.Fips202.absorb, SHA3.Internal.absorb, Fin.foldl_eq_finRange_foldl,
    cast (m := (n + SHA3.Internal.padLen r n) / r) (by simp [Nat.add_comm]),
    show zeros 1600 = bitsLsb (0 : BitVec 1600) by ext; simp]
  refine (List.foldl_hom bitsLsb fun S i => ?_).symm
  rw [hf]; refine congrArg F ?_; ext k hk
  by_cases h : k < r <;>
    simp [Vector.getElem_append, h, hk, block, Nat.mul_comm r, ← BitVec.getLsbD_eq_getElem]

/-- Algorithm 8, steps 8 and 10: the block of output and the next state. -/
theorem squeezeStep (r) (hr : r ≤ 1600) (S : BitVec 1600) :
    bitsLsb (SHA3.Internal.squeezeStep f r S).1 = Trunc r (bitsLsb S) (by simpa) ∧
      bitsLsb (SHA3.Internal.squeezeStep f r S).2 = F (bitsLsb S) :=
  ⟨by ext i hi; simp [SHA3.Internal.squeezeStep, ← BitVec.getLsbD_eq_getElem, hi], hf S⟩

/-- Algorithm 8, steps 7 to 10, for every rate, state and length of output. -/
theorem sponge_squeeze (r S d hr) :
    bitsLsb (SHA3.Internal.squeeze f r S d hr) = squeeze F r d hr (bitsLsb S) [] := by
  have shift (k : Nat) (S) : Nat.repeat F k (F S) = Nat.repeat F (k + 1) S := by
    induction k <;> simp_all [Nat.repeat]
  fun_induction SHA3.Internal.squeeze f r S d hr with
  | case1 S d h =>
    ext i hi
    have : i < r := by omega
    simp [getElem_squeeze, Nat.div_eq_of_lt this, Nat.mod_eq_of_lt this, Nat.repeat, ← BitVec.getLsbD_eq_getElem, hi]
  | case2 S d h Z X ih =>
    ext i hi
    rw [getElem_bitsLsb, BitVec.getElem_cast, BitVec.getElem_append, getElem_squeeze]
    split
    next h => simp [Z, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, Nat.repeat, ← BitVec.getLsbD_eq_getElem, h]
    next h =>
      obtain ⟨j, rfl⟩ : ∃ j, i = j + r := ⟨i - r, by omega⟩
      rw [← getElem_bitsLsb, ih, getElem_squeeze]
      simp [hf, shift, Nat.add_div_right _ hr.1]
end

/-- Algorithm 8 at width 1600 with pad10*1, over any two functions that agree. -/
theorem sponge {f F} (hf : ∀ S, bitsLsb (f S) = F (bitsLsb S)) (r) (N : BitVec n) (d hr) :
    bitsLsb (SHA3.Internal.sponge f r N d hr) = SPONGE F pad10s1 r (bitsLsb N) d hr := by
  have : NeZero r := ⟨by omega⟩
  ext i hi
  simp [SHA3.Internal.sponge, sponge_squeeze hf, sponge_absorb hf r hr.2, getElem_squeeze, getElem_SPONGE,
    -getElem_bitsLsb]

/-- 5.2, for every capacity, message and length of output. -/
theorem keccak (c) (N : BitVec n) (d hc) : bitsLsb (SHA3.Internal.keccak c N d hc) = KECCAK c (bitsLsb N) d hc :=
  sponge (keccak_f .w1600) ..

/-! ## 6.1 and 6.2 on bits, for every message and length of output -/

theorem sha3_224_bits (M : BitVec n) : bitsLsb (SHA3.sha3_224_bits M) = SHA3_224 (bitsLsb M) := by
  rw [SHA3.sha3_224_bits, keccak, bitsLsb_append]; rfl
theorem sha3_256_bits (M : BitVec n) : bitsLsb (SHA3.sha3_256_bits M) = SHA3_256 (bitsLsb M) := by
  rw [SHA3.sha3_256_bits, keccak, bitsLsb_append]; rfl
theorem sha3_384_bits (M : BitVec n) : bitsLsb (SHA3.sha3_384_bits M) = SHA3_384 (bitsLsb M) := by
  rw [SHA3.sha3_384_bits, keccak, bitsLsb_append]; rfl
theorem sha3_512_bits (M : BitVec n) : bitsLsb (SHA3.sha3_512_bits M) = SHA3_512 (bitsLsb M) := by
  rw [SHA3.sha3_512_bits, keccak, bitsLsb_append]; rfl
theorem shake128_bits (M : BitVec n) (d : Nat) : bitsLsb (SHA3.shake128_bits M d) = SHAKE128 (bitsLsb M) d := by
  rw [SHA3.shake128_bits, keccak, bitsLsb_append]; rfl
theorem shake256_bits (M : BitVec n) (d : Nat) : bitsLsb (SHA3.shake256_bits M d) = SHAKE256 (bitsLsb M) d := by
  rw [SHA3.shake256_bits, keccak, bitsLsb_append]; rfl

/-! ## The same on bytes, in the order of B.1 -/

theorem sha3_224 (M : Vector UInt8 n) :
    bytes (SHA3.sha3_224 M) = bytesOfBitsLsb (n := 28) (SHA3_224 (bitsOfBytesLsb (bytes M))) := by
  rw [← ofBytesLE, ← sha3_224_bits]; exact toBytesLE _
theorem sha3_256 (M : Vector UInt8 n) :
    bytes (SHA3.sha3_256 M) = bytesOfBitsLsb (n := 32) (SHA3_256 (bitsOfBytesLsb (bytes M))) := by
  rw [← ofBytesLE, ← sha3_256_bits]; exact toBytesLE _
theorem sha3_384 (M : Vector UInt8 n) :
    bytes (SHA3.sha3_384 M) = bytesOfBitsLsb (n := 48) (SHA3_384 (bitsOfBytesLsb (bytes M))) := by
  rw [← ofBytesLE, ← sha3_384_bits]; exact toBytesLE _
theorem sha3_512 (M : Vector UInt8 n) :
    bytes (SHA3.sha3_512 M) = bytesOfBitsLsb (n := 64) (SHA3_512 (bitsOfBytesLsb (bytes M))) := by
  rw [← ofBytesLE, ← sha3_512_bits]; exact toBytesLE _
theorem shake128 (M : Vector UInt8 n) (d : Nat) :
    bytes (SHA3.shake128 M d) = bytesOfBitsLsb (SHAKE128 (bitsOfBytesLsb (bytes M)) (8 * d)) := by
  rw [← ofBytesLE, ← shake128_bits]; exact toBytesLE _
theorem shake256 (M : Vector UInt8 n) (d : Nat) :
    bytes (SHA3.shake256 M d) = bytesOfBitsLsb (SHAKE256 (bitsOfBytesLsb (bytes M)) (8 * d)) := by
  rw [← ofBytesLE, ← shake256_bits]; exact toBytesLE _

end Agree.Fips202
