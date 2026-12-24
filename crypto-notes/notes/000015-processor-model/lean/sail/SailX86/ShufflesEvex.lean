import SailX86.ShufflesMac
/-! # Shuffles by an immediate, and vpmultishiftqb, by EVEX -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

theorem eShufps (bs h) (H : ehd bs = some h) (ok : (h.map == 1 && h.pp == 0#2 && h.op == 0xc6#8 && !h.w && !h.bc && bs.length == (h.rm bs h.full).fin + 1 && evexOk [.avx512] h (bs.getD 5 0#8)) = true) :
    Executes bs [.avx512] (vI .vshufps [.v (h.reg bs) h.vl, .v h.v h.vl, h.op2 (h.rm bs h.full) h.vl, .imm ((bs.getD (h.rm bs h.full).fin 0#8).setWidth 64)] h.aaa (h.z == 1#1)) := by
  shuf_evex ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, b0⟩, hl⟩, ok⟩
  all_goals
    vec_sem [hv, EH.vl, nb, imm8_nat, lane_el] at h1
    shuf_evex_run
    rw [slice_shufps _ _ _ (by decide) hj]; two_sources j % 4 < 2
theorem eShufpd (bs h) (H : ehd bs = some h) (ok : (h.map == 1 && h.pp == 1#2 && h.op == 0xc6#8 && h.w && !h.bc && bs.length == (h.rm bs h.full).fin + 1 && evexOk [.avx512] h (bs.getD 5 0#8)) = true) :
    Executes bs [.avx512] (vI .vshufpd [.v (h.reg bs) h.vl, .v h.v h.vl, h.op2 (h.rm bs h.full) h.vl, .imm ((bs.getD (h.rm bs h.full).fin 0#8).setWidth 64)] h.aaa (h.z == 1#1)) := by
  shuf_evex ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, b0⟩, hl⟩, ok⟩
  all_goals
    vec_sem [hv, EH.vl, nb, imm8_nat, lane_el] at h1
    shuf_evex_run
    rw [slice_shufpd _ _ _ (by decide) hj]; two_sources j % 2 = 0
theorem eAlignq (bs h) (H : ehd bs = some h) (ok : (h.map == 3 && h.pp == 1#2 && h.op == 0x03#8 && h.w && !h.bc && bs.length == (h.rm bs h.full).fin + 1 && evexOk [.avx512] h (bs.getD 5 0#8)) = true) :
    Executes bs [.avx512] (vI .valignq [.v (h.reg bs) h.vl, .v h.v h.vl, h.op2 (h.rm bs h.full) h.vl, .imm ((bs.getD (h.rm bs h.full).fin 0#8).setWidth 64)] h.aaa (h.z == 1#1)) := by
  shuf_evex ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, b0⟩, hl⟩, ok⟩
  all_goals
    vec_sem [hv, EH.vl, nb, imm8_nat, Vec.alignElems] at h1
    shuf_evex_run
    rw [slice_valign _ _ _ (by simp [isVl]) hj]; simp only [seval]; split <;> elems [hr]
theorem ePermilpd (bs h) (H : ehd bs = some h) (ok : (h.map == 3 && h.pp == 1#2 && h.op == 0x05#8 && h.w && !h.bc && bs.length == (h.rm bs h.full).fin + 1 && evexOk [.avx512] h (bs.getD 5 0#8)) = true) :
    Executes bs [.avx512] (vI .vpermilpd [.v (h.reg bs) h.vl, h.op2 (h.rm bs h.full) h.vl, .imm ((bs.getD (h.rm bs h.full).fin 0#8).setWidth 64)] h.aaa (h.z == 1#1)) := by
  shuf_evex ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, b0⟩, hl⟩, ok⟩
  all_goals
    vec_sem [hv, EH.vl, nb, imm8_nat, lane_el] at h1
    shuf_evex_run
    rw [slice_permilpd _ _ (by decide) hj]; elems [hr]
theorem eShufi64x2 (bs h) (H : ehd bs = some h) (ok : (h.map == 3 && h.pp == 1#2 && h.op == 0x43#8 && h.w && !h.bc && (h.ll == 1 || h.ll == 2) && bs.length == (h.rm bs h.full).fin + 1 && evexOk [.avx512] h (bs.getD 5 0#8)) = true) :
    Executes bs [.avx512] (vI .vshufi64x2 [.v (h.reg bs) h.vl, .v h.v h.vl, h.op2 (h.rm bs h.full) h.vl, .imm ((bs.getD (h.rm bs h.full).fin 0#8).setWidth 64)] h.aaa (h.z == 1#1)) := by
  shuf_evex ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, b0⟩, l0⟩, hl⟩, ok⟩
  all_goals try (exfalso; revert l0; decide)
  all_goals
    vec_sem [hv, EH.vl, nb, imm8_nat, Vec.shufBlocks] at h1
    shuf_evex_run
    first | (rw [slice_shuf256 _ _ _ hj]; two_sources j / 2 < 1) | (rw [slice_shuf512 _ _ _ hj]; two_sources j / 2 < 2; all_goals rw [Z])
theorem eMultishift (bs h) (H : ehd bs = some h) (ok : (h.map == 2 && h.pp == 1#2 && h.op == 0x83#8 && h.w && !h.bc && bs.length == (h.rm bs h.full).fin && evexOk [.avx512, .vbmi] h (bs.getD 5 0#8)) = true) :
    Executes bs [.avx512, .vbmi] (vI .vpmultishiftqb (evexOps bs h) h.aaa (h.z == 1#1)) := by
  shuf_evex ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, b0⟩, hl⟩, ok⟩
  all_goals
    vec_sem [hv, EH.vl, nb, imm8_nat, lane_el, Vec.isBcast, Option.any_some, Option.any_none] at h1
    shuf_evex_run
    rw [slice_multishift _ _ (by decide) hj, ← rol_neg]; simp only [Vec.zero]; elems [hr]; rfl

end SailX86
