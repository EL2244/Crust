import SailX86.WP
import X86
import Isa.Word
/-! # The S-box and the products by 2 and 3, all cases -/
namespace SailX86
open Sail _root_.X86 _root_.X86.Functions Isa

set_option maxRecDepth 100000
def gfStep (b : BitVec 8) (i : Nat) (s : BitVec 9 × BitVec 9) : BitVec 9 × BitVec 9 :=
  (s.1 <<< 1 ^^^ (((s.1 <<< 1).extractLsb' 8 1).signExtend 9 &&& 0b100011011#9), s.2 ^^^ ((b.extractLsb' i 1).signExtend 9 &&& s.1))
def gfMul (a b : BitVec 8) : BitVec 8 := (gfStep b 7 (gfStep b 6 (gfStep b 5 (gfStep b 4 (gfStep b 3 (gfStep b 2 (gfStep b 1 (gfStep b 0 (a.setWidth 9, 0#9))))))))).2.extractLsb' 0 8
theorem access1 (x : BitVec 9) : BitVec.access x 8 = x.extractLsb' 8 1 := by revert x; decide +kernel
theorem gf_mul : gf2p8_mul = gfMul := by
  funext a b; unfold gf2p8_mul
  simp only [range_eq, access1]; rfl
theorem gf_small : ∀ a : BitVec 8, GF8.mul 1 a.toNat = a.toNat ∧ GF8.mul 2 a.toNat = (gf2p8_mul a 2#8).toNat ∧ GF8.mul 3 a.toNat = (gf2p8_mul a 3#8).toNat := by
  rw [gf_mul]; decide +kernel
theorem sbox_eq : ∀ a : BitVec 8, GF8.sbox a.toNat = (aes_sbox a).toNat := by
  unfold aes_sbox gf2p8_inv; rw [gf_mul]; decide +kernel

end SailX86
