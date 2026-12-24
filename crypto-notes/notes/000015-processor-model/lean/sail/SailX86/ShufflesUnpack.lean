import SailX86.ShufflesMac
/-! # Unpacking by EVEX -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

theorem eUnpcklbw (bs h) (H : ehd bs = some h) (ok : (h.map == 1 && h.pp == 1#2 && h.op == 0x60#8 && !h.w && !h.bc && bs.length == (h.rm bs h.full).fin && evexOk [.avx512] h (bs.getD 5 0#8)) = true) :
    Executes bs [.avx512] (vI .vpunpcklbw (evexOps bs h) h.aaa (h.z == 1#1)) := by
  shuf_evex ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, b0⟩, hl⟩, ok⟩
  all_goals
    vec_sem [hv, EH.vl, nb, imm8_nat, Vec.unpack] at h1
    shuf_evex_run
    rw [slice_unpack' _ _ (by simp [isVl]) (by simp [isShort]) (by decide) hj]; two_sources j % 2 = 0
theorem eUnpcklwd (bs h) (H : ehd bs = some h) (ok : (h.map == 1 && h.pp == 1#2 && h.op == 0x61#8 && !h.w && !h.bc && bs.length == (h.rm bs h.full).fin && evexOk [.avx512] h (bs.getD 5 0#8)) = true) :
    Executes bs [.avx512] (vI .vpunpcklwd (evexOps bs h) h.aaa (h.z == 1#1)) := by
  shuf_evex ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, b0⟩, hl⟩, ok⟩
  all_goals
    vec_sem [hv, EH.vl, nb, imm8_nat, Vec.unpack] at h1
    shuf_evex_run
    rw [slice_unpack' _ _ (by simp [isVl]) (by simp [isShort]) (by decide) hj]; two_sources j % 2 = 0
theorem eUnpckldq (bs h) (H : ehd bs = some h) (ok : (h.map == 1 && h.pp == 1#2 && h.op == 0x62#8 && !h.w && !h.bc && bs.length == (h.rm bs h.full).fin && evexOk [.avx512] h (bs.getD 5 0#8)) = true) :
    Executes bs [.avx512] (vI .vpunpckldq (evexOps bs h) h.aaa (h.z == 1#1)) := by
  shuf_evex ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, b0⟩, hl⟩, ok⟩
  all_goals
    vec_sem [hv, EH.vl, nb, imm8_nat, Vec.unpack] at h1
    shuf_evex_run
    rw [slice_unpack' _ _ (by simp [isVl]) (by simp [isShort]) (by decide) hj]; two_sources j % 2 = 0
theorem eUnpckhbw (bs h) (H : ehd bs = some h) (ok : (h.map == 1 && h.pp == 1#2 && h.op == 0x68#8 && !h.w && !h.bc && bs.length == (h.rm bs h.full).fin && evexOk [.avx512] h (bs.getD 5 0#8)) = true) :
    Executes bs [.avx512] (vI .vpunpckhbw (evexOps bs h) h.aaa (h.z == 1#1)) := by
  shuf_evex ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, b0⟩, hl⟩, ok⟩
  all_goals
    vec_sem [hv, EH.vl, nb, imm8_nat, Vec.unpack] at h1
    shuf_evex_run
    rw [slice_unpack' _ _ (by simp [isVl]) (by simp [isShort]) (by decide) hj]; two_sources j % 2 = 0
theorem eUnpckhwd (bs h) (H : ehd bs = some h) (ok : (h.map == 1 && h.pp == 1#2 && h.op == 0x69#8 && !h.w && !h.bc && bs.length == (h.rm bs h.full).fin && evexOk [.avx512] h (bs.getD 5 0#8)) = true) :
    Executes bs [.avx512] (vI .vpunpckhwd (evexOps bs h) h.aaa (h.z == 1#1)) := by
  shuf_evex ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, b0⟩, hl⟩, ok⟩
  all_goals
    vec_sem [hv, EH.vl, nb, imm8_nat, Vec.unpack] at h1
    shuf_evex_run
    rw [slice_unpack' _ _ (by simp [isVl]) (by simp [isShort]) (by decide) hj]; two_sources j % 2 = 0
theorem eUnpckhdq (bs h) (H : ehd bs = some h) (ok : (h.map == 1 && h.pp == 1#2 && h.op == 0x6a#8 && !h.w && !h.bc && bs.length == (h.rm bs h.full).fin && evexOk [.avx512] h (bs.getD 5 0#8)) = true) :
    Executes bs [.avx512] (vI .vpunpckhdq (evexOps bs h) h.aaa (h.z == 1#1)) := by
  shuf_evex ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, b0⟩, hl⟩, ok⟩
  all_goals
    vec_sem [hv, EH.vl, nb, imm8_nat, Vec.unpack] at h1
    shuf_evex_run
    rw [slice_unpack' _ _ (by simp [isVl]) (by simp [isShort]) (by decide) hj]; two_sources j % 2 = 0

end SailX86
