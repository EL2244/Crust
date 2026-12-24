import SailX86.ShufflesMac
/-! # Permutations from two tables -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

theorem ePermi2b (bs h) (H : ehd bs = some h) (ok : (h.map == 2 && h.pp == 1#2 && h.op == 0x75#8 && !h.w && !h.bc && bs.length == (h.rm bs h.full).fin && evexOk [.avx512, .vbmi] h (bs.getD 5 0#8)) = true) :
    Executes bs [.avx512, .vbmi] (vI .vpermi2b (evexOps bs h) h.aaa (h.z == 1#1)) := by
  shuf_evex ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, b0⟩, hl⟩, ok⟩
  all_goals
    vec_sem [hv, EH.vl, nb, imm8_nat, Vec.permV, Vec.permQ, Vec.perm2, Vec.noNarrowBcast, Vec.isBcast, Option.any_some, Option.any_none] at h1
    shuf_evex_run
    refine perm2w_done hj (by simp [isVl]) (by simp [isShort]) (by decide) (by decide) (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_) <;> elems [hr]
theorem ePermi2w (bs h) (H : ehd bs = some h) (ok : (h.map == 2 && h.pp == 1#2 && h.op == 0x75#8 && h.w && !h.bc && bs.length == (h.rm bs h.full).fin && evexOk [.avx512] h (bs.getD 5 0#8)) = true) :
    Executes bs [.avx512] (vI .vpermi2w (evexOps bs h) h.aaa (h.z == 1#1)) := by
  shuf_evex ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, b0⟩, hl⟩, ok⟩
  all_goals
    vec_sem [hv, EH.vl, nb, imm8_nat, Vec.permV, Vec.permQ, Vec.perm2, Vec.noNarrowBcast, Vec.isBcast, Option.any_some, Option.any_none] at h1
    shuf_evex_run
    refine perm2w_done hj (by simp [isVl]) (by simp [isShort]) (by decide) (by decide) (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_) <;> elems [hr]
theorem ePermi2d (bs h) (H : ehd bs = some h) (ok : (h.map == 2 && h.pp == 1#2 && h.op == 0x76#8 && !h.w && !h.bc && bs.length == (h.rm bs h.full).fin && evexOk [.avx512] h (bs.getD 5 0#8)) = true) :
    Executes bs [.avx512] (vI .vpermi2d (evexOps bs h) h.aaa (h.z == 1#1)) := by
  shuf_evex ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, b0⟩, hl⟩, ok⟩
  all_goals
    vec_sem [hv, EH.vl, nb, imm8_nat, Vec.permV, Vec.permQ, Vec.perm2, Vec.noNarrowBcast, Vec.isBcast, Option.any_some, Option.any_none] at h1
    shuf_evex_run
    refine perm2w_done hj (by simp [isVl]) (by simp [isShort]) (by decide) (by decide) (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_) <;> elems [hr]
theorem ePermt2w (bs h) (H : ehd bs = some h) (ok : (h.map == 2 && h.pp == 1#2 && h.op == 0x7d#8 && h.w && !h.bc && bs.length == (h.rm bs h.full).fin && evexOk [.avx512] h (bs.getD 5 0#8)) = true) :
    Executes bs [.avx512] (vI .vpermt2w (evexOps bs h) h.aaa (h.z == 1#1)) := by
  shuf_evex ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, b0⟩, hl⟩, ok⟩
  all_goals
    vec_sem [hv, EH.vl, nb, imm8_nat, Vec.permV, Vec.permQ, Vec.perm2, Vec.noNarrowBcast, Vec.isBcast, Option.any_some, Option.any_none] at h1
    shuf_evex_run
    refine perm2w_done hj (by simp [isVl]) (by simp [isShort]) (by decide) (by decide) (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_) <;> elems [hr]
theorem ePermt2d (bs h) (H : ehd bs = some h) (ok : (h.map == 2 && h.pp == 1#2 && h.op == 0x7e#8 && !h.w && !h.bc && bs.length == (h.rm bs h.full).fin && evexOk [.avx512] h (bs.getD 5 0#8)) = true) :
    Executes bs [.avx512] (vI .vpermt2d (evexOps bs h) h.aaa (h.z == 1#1)) := by
  shuf_evex ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, b0⟩, hl⟩, ok⟩
  all_goals
    vec_sem [hv, EH.vl, nb, imm8_nat, Vec.permV, Vec.permQ, Vec.perm2, Vec.noNarrowBcast, Vec.isBcast, Option.any_some, Option.any_none] at h1
    shuf_evex_run
    refine perm2w_done hj (by simp [isVl]) (by simp [isShort]) (by decide) (by decide) (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_) <;> elems [hr]

end SailX86
