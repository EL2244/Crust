import Replay.Words
/-! Two more faster forms for the compiled runs, each proved equal to the form that it replaces. -/
open Aeneas Aeneas.Std Result Error
namespace Replay

@[noinline] def imulLong {ty} (x y : IScalar ty) : Result (IScalar ty) := IScalar.tryMk ty (x.val * y.val)
/-- Whether a number of 128 bits is one of 64 bits with its sign extended. -/
@[always_inline, inline] def short (n : Nat) : Bool := hi n == ((lo n).toInt64 >>> 63).toUInt64
/-- The product of two such numbers does not overflow. -/
@[always_inline, inline] def imulShort {ty} (x y : IScalar ty) : Result (IScalar ty) :=
  if ty.numBits = 128 ∧ short x.bv.toNat ∧ short y.bv.toNat then ok ⟨bmul (iw ty) x.bv y.bv⟩ else imulLong x y
theorem short_le {w} (h : w = 128) (x : BitVec w) (s : short x.toNat) : x.toInt.natAbs ≤ 2 ^ 63 := by
  subst h
  simp only [short, beq_iff_eq, ← UInt64.toNat_inj, sign_toNat, hi_toNat, lo_toNat_word] at s
  have := x.isLt
  rw [BitVec.toInt_eq_toNat_cond]
  split at s <;> split <;> omega
@[csimp] theorem imulWide_eq : @imulWide = @imulShort := by
  funext ty x y
  unfold imulShort
  split
  · next h =>
    have p : (x.val * y.val).natAbs ≤ 2 ^ 63 * 2 ^ 63 := by
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul (short_le h.1 _ h.2.1) (short_le h.1 _ h.2.2)
    rw [imulWide, itry, if_pos (by rw [h.1]; omega), bmul_eq (i5 ty)]
    simp only [IScalar.val, BitVec.ofInt_mul, BitVec.ofInt_toInt]
  · rfl

@[always_inline, inline] def urotl {ty} (x : UScalar ty) (s : U32) : UScalar ty :=
  let k := lo s.bv.toNat % lo ty.numBits
  ⟨bor (uw ty) (bshl (uw ty) x.bv k) (bshr (uw ty) (bshr (uw ty) x.bv 1) (lo ty.numBits - 1 - k))⟩
@[csimp] theorem urotl_eq : @UScalar.rotate_left = @urotl := by
  funext ty x s
  have h5 := u5 ty
  have w : (lo ty.numBits).toNat = ty.numBits := by rw [lo_toNat_word]; omega
  have k : (lo s.bv.toNat % lo ty.numBits).toNat = s.val % ty.numBits := by
    rw [UInt64.toNat_mod, w, lo_small (by decide)]; rfl
  have lt : s.val % ty.numBits < ty.numBits := Nat.mod_lt _ (by omega)
  have one : (1 : UInt64).toNat = 1 := rfl
  have v : (lo ty.numBits - 1).toNat = ty.numBits - 1 := by rw [sub_word _ _ (by omega), w, one]
  have r : (lo ty.numBits - 1 - lo s.bv.toNat % lo ty.numBits).toNat = ty.numBits - 1 - s.val % ty.numBits := by
    rw [sub_word _ _ (by omega), v, k]
  simp only [UScalar.rotate_left, urotl]
  rw [bor_eq, bshl_eq _ _ _ (by omega), bshr_eq _ _ _ (by omega), bshr_eq _ _ _ (by omega), k, r, one, ← BitVec.shiftRight_add,
    BitVec.rotateLeft, BitVec.rotateLeftAux]
  congr 3; omega
end Replay
