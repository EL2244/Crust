import SailX86.AluAdx
import SailX86.AluImm
import SailX86.AluInc
import SailX86.AluRm
import SailX86.AluTest
import SailX86.ArEvex
import SailX86.ArMadd
import SailX86.ArMul
import SailX86.ArShift2
import SailX86.ArVex
import SailX86.BBmi
import SailX86.BMask
import SailX86.BMul
import SailX86.BShift
import SailX86.BTest
import SailX86.KJump
import SailX86.KLea
import SailX86.KMov
import SailX86.KMx
import SailX86.KSse
import SailX86.MvBcast
import SailX86.MvBlend
import SailX86.MvDqu
import SailX86.MvElem
import SailX86.MvQ
import SailX86.MvWide
import SailX86.PPerm
import SailX86.PShift
import SailX86.SMov
import SailX86.VAdd
import SailX86.GoMore
import SailX86.KNop
import SailX86.Rows
import Isa.X86.Decode.Words
/-! # The rows of Decode/Words -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
theorem alu_group (d : BitVec 3) : aluMn (group1_op d.toNat) = alu d.toNat := by revert d; decide +kernel
theorem alu_op (o : Byte) : o.toNat < 64 → aluMn (opcode_to_alu o.toNat) = alu (o.toNat / 8) := by revert o; decide +kernel
theorem legacyMoves_ok : ∀ r ∈ legacyMoves, r.Sound := by
  rows [legacyMoves]
  · hrow nop90 []
  · hrow nopRm []
  · hrow prefetchForm []
  · hrow lfenceForm []
  · hrow pushReg []
  · hrow popReg []
  · hrow retForm []
  · hrow callForm []
  · exact fun bs h H ok hl => ⟨(jmpForm bs h H (by simp only [Bool.and_eq_true, beq_iff_eq] at ok hl; simp [ok, hl])).mono nofun, rfl⟩
  · exact fun bs h H ok hl => ⟨(jmpForm bs h H (by simp only [Bool.and_eq_true, beq_iff_eq] at ok hl; simp [ok, hl])).mono nofun, rfl⟩
  · hrow jccShort []
  · hrow jccNear []
  · hrow leaForm []
  · hrow xchgReg []
  · hrow cmovForm []
  · hrow movByte []
  · hrow movImm []
  · hrow movB8 []
  · hrow movExt []
  · hrow ldmx []
  · hrow stmx []
  · hrow pxorReg []
  · hrow movqTo []
  · hrow movqLoad []
  · hrow movLoad []
  · hrow movStore []
theorem legacyAlu_ok : ∀ r ∈ legacyAlu, r.Sound := by
  rows [legacyAlu]
  · hrow adx [.adx]
  · hrow aluImm8 []; rw [← alu_group]; exact aluImm8 bs h H (by simp only [Bool.and_eq_true, beq_iff_eq] at ok ⊢; simp only [ok, hl, and_self])
  · hrow aluImm32 []; rw [← alu_group]; exact aluImm32 bs h H (by simp only [Bool.and_eq_true, beq_iff_eq] at ok ⊢; simp only [ok, hl, and_self])
  · hrow aluAcc []; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok; rw [← alu_op _ ok.1.2]; exact aluAcc bs h H (by simp [ok, hl])
  · hrow incRm []
  · hrow decRm []
  · hrow cmpByte []
  · hrow aluRegRm []; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok; rw [← alu_op _ ok.1.2]; exact aluRegRm bs h H (by simp [ok, hl])
  · hrow aluRmReg []; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok; rw [← alu_op _ ok.1.2]; exact aluRmReg bs h H (by simp [ok, hl])
  · hrow testRm []
  · hrow testImm []
  · hrow testAcc []
  · hrow negRm []
theorem legacyBits_ok : ∀ r ∈ legacyBits, r.Sound := by
  rows [legacyBits]
  · hrow imulRm []
  · hrow (imulImm 1 _ (.inl ⟨rfl, rfl⟩)) []
  · hrow (imulImm 4 _ (.inr ⟨rfl, rfl⟩)) []
  · hrow btF []
  · hrow shiftZero []
  · hrow shiftImm8 []
  · hrow shiftOne []
  · hrow shlCl []
  · hrow dshift []
theorem vexArith_ok : ∀ r ∈ vexArith, r.Sound := by
  rows [vexArith]
  · vrow vCmpeqq []
  · vrow vCmpgtw []
  · vrow vAddusb []
  · vrow vSignd []
  · vrow vMuludq []
  · vrow vMuldq []
  · vrow v_vpsrlw []
  · vrow v_vpsraw []
  · vrow v_vpsllw []
  · vrow v_vpsrld []
  · vrow v_vpsrad []
  · vrow v_vpslld []
  · vrow v_vpsrlq []
  · vrow v_vpsllq []
  · vrow v_vpsrldq []
  · vrow vAddb []
  · vrow vAddd []
  · vrow vSubb []
  · vrow vSubd []
  · vrow vSubq []
  · vrow vAnd []
  · vrow vOr []
  · vrow vXor []
  · vrow vexAddq []
theorem vexBits_ok : ∀ r ∈ vexBits, r.Sound := by
  rows [vexBits]
  · vrow mulxF [.bmi]
  · vrow shiftX [.bmi]
  · vrow shiftX [.bmi]
  · vrow shiftX [.bmi]
  · vrow rorxF [.bmi]
  · vrow andnF [.bmi]
  · vrow bzhiF [.bmi]
  · vrow kLogic [.avx512]
  · vrow kLogic [.avx512]
  · vrow kNot [.avx512]
  · vrow kOrtest [.avx512]
  · vrow kFromR [.avx512]
  · vrow kFromR [.avx512]
  · vrow kToR [.avx512]
  · vrow kLoad [.avx512]
  · vrow ptest []
theorem vexMoves_ok : ∀ r ∈ vexMoves, r.Sound := by
  rows [vexMoves]
  · vrow vldmx []
  · vrow vstmx []
  · vrow vzero []
theorem vexVMoves_ok : ∀ r ∈ vexVMoves, r.Sound := by
  rows [vexVMoves]
  · vrow vexBcastB []
  · vrow vexBcastD []
  · vrow vexBcastQ []
  · vrow vexBcast128 []
  · vrow vexBlendD []
  · vrow vexBlendVb []
  · vrow vexDquLoad []
  · vrow vexDqaLoad []
  · vrow vexDquStore []
  · vrow vexDqaStore []
  · vrow vexExtrQ []
  · vrow vexInsrQ []
  · vrow vexInsert128 []
  · vrow vexQFrom []
  · vrow vexDFrom []
  · vrow vexQTo []
  · vrow vexDTo []
  · vrow vexQLoad []
  · vrow vexQStore []
  · vrow vexWideZbd []
  · vrow vexWideZwq []
  · vrow vexWideSwq []
  · vrow vexShdup []
theorem vexPerm_ok : ∀ r ∈ vexPerm, r.Sound := by
  rows [vexPerm]
  · vrow vexPermq []
  · vrow vexShufd []
  · vrow vexUnpcklwd []
  · vrow vexPermd []
  · vrow vexShufb []
  · vrow vexSllvd []
  · vrow vexSllvq []
  · vrow vexSravd []
  · vrow vexUnpcklq []
  · vrow vexUnpckhq []
  · vrow vCmpGtq []
theorem evexArith_ok : ∀ r ∈ evexArith, r.Sound := by
  rows [evexArith]
  · erow eSubq [.avx512]
  · erow eAndq [.avx512]
  · erow eOrq [.avx512]
  · erow eXorq [.avx512]
  · erow eMaddlo [.avx512, .ifma]
  · erow eMaddhi [.avx512, .ifma]
  · erow eXord [.avx512]
  · erow eMuludq [.avx512]
  · erow eMuldq [.avx512]
  · erow e_vpsraq [.avx512]
  · erow e_vpsrlq [.avx512]
  · erow e_vpsllq [.avx512]
  · erow evexAddq [.avx512]
theorem evexBits_ok : ∀ r ∈ evexBits, r.Sound := by
  rows [evexBits]
  · erow testm [.avx512]
  · erow testm [.avx512]
  · erow cmpltu [.avx512]
  · erow movq2m [.avx512]
theorem evexVMoves_ok : ∀ r ∈ evexVMoves, r.Sound := by
  rows [evexVMoves]
  · erow evexBcastQ [.avx512]
  · erow evexBcastR [.avx512]
  · erow evexBcast64x2_1 [.avx512]
  · erow evexBcast64x2_2 [.avx512]
  · erow evexBlendMq [.avx512]
  · erow evexDqu64Load [.avx512]
  · erow evexDqa64Load [.avx512]
  · erow evexDqu16Load [.avx512]
  · erow evexDqu64Store [.avx512]
  · erow evexExtrQ [.avx512]
  · erow evexQFrom [.avx512]
  · erow evexQTo [.avx512]
theorem evexPerm_ok : ∀ r ∈ evexPerm, r.Sound := by
  rows [evexPerm]
  · erow evexPermq [.avx512]; omega
  · erow evexShufd [.avx512]
  · erow evexUnpcklq [.avx512]
  · erow evexUnpckhq [.avx512]
  · erow evexPermi2q [.avx512]
  · erow evexPermt2q [.avx512]
  · erow evexShufb [.avx512]
  · erow evexSllvq [.avx512]
  · erow evexShrdq [.avx512, .vbmi2]
  · erow evexTernq [.avx512]
  · erow evexDqa64Back [.avx512]

end SailX86
