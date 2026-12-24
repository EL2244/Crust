import SailX86.Rows
import SailX86.MasksK
import SailX86.MasksVex
import SailX86.MasksMsk
import SailX86.MasksEvex
import SailX86.MasksTest
import SailX86.MasksCompress
import Isa.X86.Decode.Masks
/-! # The rows of Decode/Masks -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option hygiene false in
macro "vrow' " t:term:max fs:term:max : tactic => `(tactic| (
  intro bs h H ok hl
  have v := vex_ok $fs (by decide +kernel) ok
  have hh := vhd_head H
  row_facts
  refine ⟨Executes.mono (fs := $fs) ($t bs h H ?_) (by needs_ok), rfl⟩
  simp only [vexOkBin, kOk, kRmOk, vexOkUn, mskOk, bmiOk, Bool.and_eq_true, v, and_true]
  simp only [VH.rm, rmo_isReg, beq_iff_eq] at ok hl ⊢
  try rw [rmo_fin (by simp only [ok])] at hl
  try rw [rmo_fin (by simp only [ok])]
  simp [ok, hl, -List.getD_eq_getElem?_getD]))
set_option hygiene false in
macro "erow' " t:term:max fs:term:max : tactic => `(tactic| (
  intro bs h H ok hl
  have v := evex_ok $fs (by decide +kernel) ok
  have hh := ehd_head H
  row_facts
  refine ⟨Executes.mono (fs := $fs) ($t bs h H ?_) (by needs_ok), rfl⟩
  simp only [cmpOk, evexOkUn, Bool.and_eq_true, v, and_true]
  simp only [EH.rm, rmo_isReg, beq_iff_eq] at ok hl ⊢
  try rw [rmo_fin (by simp only [ok])] at hl
  try rw [rmo_fin (by simp only [ok])]
  simp_all [-List.getD_eq_getElem?_getD]))

theorem vexMasks_ok : ∀ r ∈ vexMasks, r.Sound := by
  rows [vexMasks]
  · vrow' kAndw [.avx512]
  · vrow' kOrw [.avx512]
  · vrow' kXorq [.avx512]
  · vrow' kUnpdq [.avx512]
  · vrow' kUnpwd [.avx512]
  · vrow' vMovmskps []
  · vrow' kAndb [.avx512]
  · vrow' kNotb [.avx512]
  · vrow' kXorb [.avx512]
  · vrow' kUnpbw [.avx512]
  · vrow' vCmpgtb []
  · vrow' vCmpgtd []
  · vrow' vCmpeqb []
  · vrow' vCmpeqw []
  · vrow' vCmpeqd []
  · vrow' kLoadb [.avx512]
  · vrow' kStoreb [.avx512]
  · vrow' kStored [.avx512]
  · vrow' kFromRb [.avx512]
  · vrow' kToRb [.avx512]
  · vrow' kOrtestb [.avx512]
  · vrow' vMovmskb []
  · vrow' kFromRd [.avx512]
  · vrow' kToRd [.avx512]
  · vrow' kToRq [.avx512]
  · vrow' andn32 [.bmi]
  · vrow' bzhi32 [.bmi]
  · vrow' vAbsw []
  · vrow' vAbsd []
theorem evexMasks_ok : ∀ r ∈ evexMasks, r.Sound := by
  rows [evexMasks]
  · erow' eAbsw [.avx512]
  · erow' eAbsd [.avx512]
  · erow' eTestmb [.avx512]
  · erow' eTestmd [.avx512]
  · erow' eCompressb [.avx512, .vbmi2]
  · erow' eCompressw [.avx512, .vbmi2]
  · erow' eCompressd [.avx512]
  · erow' eMovm2q [.avx512]
  · erow' eCmpud [.avx512]
  · erow' eCmpd [.avx512]
  · erow' eCmpub [.avx512]
  · erow' eCmpuw [.avx512]
  · erow' eCmpb [.avx512]

end SailX86
