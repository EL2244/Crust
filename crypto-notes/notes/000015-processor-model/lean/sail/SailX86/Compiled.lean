import SailX86.CompiledSse
import SailX86.CompiledMove
import SailX86.CompiledShift
import SailX86.CompiledMul
import SailX86.Rows
import Isa.X86.Decode.Compiled
/-! # The rows of Decode/Compiled -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
theorem sse2Mn_cases : ∀ c : Byte, (sse2Mn c).isSome = true → c = 0x6f#8 ∨ c = 0x6c#8 ∨ c = 0xfd#8 ∨ c = 0xfe#8 ∨ c = 0xd4#8 ∨ c = 0xf9#8 ∨ c = 0xfa#8 ∨ c = 0xfb#8 ∨ c = 0xd5#8 ∨ c = 0xdb#8 ∨ c = 0xeb#8 := by decide +kernel
theorem sse2Sh_cases : ∀ (c : Byte) (d : BitVec 3), (sse2Sh c d).isSome = true → c = 0x71#8 ∧ d = 2#3 ∨ c = 0x71#8 ∧ d = 6#3 ∨ c = 0x72#8 ∧ d = 2#3 ∨ c = 0x72#8 ∧ d = 6#3 ∨ c = 0x73#8 ∧ d = 2#3 ∨ c = 0x73#8 ∧ d = 6#3 := by decide +kernel
theorem sseBin (bs h) (H : hd bs = some h) (ok : (h.o66 && !h.f2 && !h.f3 && h.op == 0x0f#8 && (sse2Mn (bs.getD h.k 0#8)).isSome && (h.rm bs (h.k + 1)).isReg && bs.length == h.k + 2) = true) :
    Executes bs [] (vI ((sse2Mn (bs.getD h.k 0#8)).getD .pand) [.v (reg4 h.r (regF bs (h.k + 1))) 128, .v (h.rm bs (h.k + 1)).n 128]) := by
  simp only [Bool.and_eq_true] at ok
  rcases sse2Mn_cases _ ok.1.1.2 with o | o | o | o | o | o | o | o | o | o | o <;> rw [o]
  · exact s_movdqa bs h H (by simp only [Bool.and_eq_true, o, ok, beq_self_eq_true, and_self])
  · exact s_punpcklqdq bs h H (by simp only [Bool.and_eq_true, o, ok, beq_self_eq_true, and_self])
  · exact s_paddw bs h H (by simp only [Bool.and_eq_true, o, ok, beq_self_eq_true, and_self])
  · exact s_paddd bs h H (by simp only [Bool.and_eq_true, o, ok, beq_self_eq_true, and_self])
  · exact s_paddq bs h H (by simp only [Bool.and_eq_true, o, ok, beq_self_eq_true, and_self])
  · exact s_psubw bs h H (by simp only [Bool.and_eq_true, o, ok, beq_self_eq_true, and_self])
  · exact s_psubd bs h H (by simp only [Bool.and_eq_true, o, ok, beq_self_eq_true, and_self])
  · exact s_psubq bs h H (by simp only [Bool.and_eq_true, o, ok, beq_self_eq_true, and_self])
  · exact s_pmullw bs h H (by simp only [Bool.and_eq_true, o, ok, beq_self_eq_true, and_self])
  · exact s_pand bs h H (by simp only [Bool.and_eq_true, o, ok, beq_self_eq_true, and_self])
  · exact s_por bs h H (by simp only [Bool.and_eq_true, o, ok, beq_self_eq_true, and_self])
theorem sseShift (bs h) (H : hd bs = some h) (ok : (h.o66 && !h.f2 && !h.f3 && h.op == 0x0f#8 && (sse2Sh (bs.getD h.k 0#8) (regF bs (h.k + 1))).isSome && (h.rm bs (h.k + 1)).isReg && bs.length == h.k + 3) = true) :
    Executes bs [] (vI ((sse2Sh (bs.getD h.k 0#8) (regF bs (h.k + 1))).getD .psllw) [.v (h.rm bs (h.k + 1)).n 128, .imm ((bs.getD (h.k + 2) 0#8).setWidth 64)]) := by
  simp only [Bool.and_eq_true] at ok
  rcases sse2Sh_cases _ _ ok.1.1.2 with o | o | o | o | o | o <;> rw [o.1, o.2]
  · exact s_psrlw bs h H (by simp only [Bool.and_eq_true, o, ok, beq_self_eq_true, and_self])
  · exact s_psllw bs h H (by simp only [Bool.and_eq_true, o, ok, beq_self_eq_true, and_self])
  · exact s_psrld bs h H (by simp only [Bool.and_eq_true, o, ok, beq_self_eq_true, and_self])
  · exact s_pslld bs h H (by simp only [Bool.and_eq_true, o, ok, beq_self_eq_true, and_self])
  · exact s_psrlq bs h H (by simp only [Bool.and_eq_true, o, ok, beq_self_eq_true, and_self])
  · exact s_psllq bs h H (by simp only [Bool.and_eq_true, o, ok, beq_self_eq_true, and_self])
theorem legacyCompiled_ok : ∀ r ∈ legacyCompiled, r.Sound := by
  rows [legacyCompiled]
  · hrow setForm []
  · hrow (imulImm32 1 _ (.inl ⟨rfl, rfl⟩)) []
  · hrow (imulImm32 4 _ (.inr ⟨rfl, rfl⟩)) []
  · hrow rolImm []
  · hrow shiftCl' []
  · hrow group3 []
  · hrow callReg []
  · hrow movWord []
  · hrow movqFrom []
  · hrow movdquLoad []
  · hrow movdquStore []
  · hrow sseBin []
  · hrow s_pshufd []
  · hrow sseShift []

end SailX86
