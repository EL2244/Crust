import SailX86.Rows
import SailX86.RarePop
import SailX86.RareByte
import SailX86.RareBits
import SailX86.RareRot
import Isa.X86.Decode.Rare
/-! # The rows of Decode/Rare -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
theorem alu_digit (d : BitVec 3) : aluMn (group1_op d.toNat) = alu d.toNat := by revert d; decide +kernel
theorem alu_code (o : Byte) : o.toNat < 64 → aluMn (opcode_to_alu o.toNat) = alu (o.toNat / 8) := by revert o; decide +kernel
theorem legacyRare_ok : ∀ r ∈ legacyRare, r.Sound := by
  rows [legacyRare]
  · hrow bswapF []
  · hrow btrc []
  · hrow btMem []
  · hrow btReg []
  · hrow flagOps []
  · hrow cqoF []
  · hrow aluImmByte []; rw [← alu_digit]; exact aluImmByte bs h H (by rw [ok, hl]; exact beq_self_eq_true _)
  · hrow decByte []
  · hrow imulOne []
  · hrow movImmByte []
  · hrow movsxd []
  · hrow popcntF [.popcnt]
  · hrow rorRcr []
  · hrow rolWord []
  · hrow testByte []
  · hrow aluRegByte []; rw [← alu_code _ (by simp only [Bool.and_eq_true, decide_eq_true_eq] at ok; exact ok.1.1.1.2)]; exact aluRegByte bs h H (by rw [ok, hl]; exact beq_self_eq_true _)
  · hrow aluByteReg []; rw [← alu_code _ (by simp only [Bool.and_eq_true, decide_eq_true_eq] at ok; exact ok.1.1.1.2)]; exact aluByteReg bs h H (by rw [ok, hl]; exact beq_self_eq_true _)

end SailX86
