import SailX86.ShufflesMac
/-! # Permutations by a vector of numbers -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

theorem ePermd (bs h) (H : ehd bs = some h) (ok : (h.map == 2 && h.pp == 1#2 && h.op == 0x36#8 && !h.w && !h.bc && (h.ll == 1 || h.ll == 2) && bs.length == (h.rm bs h.full).fin && evexOk [.avx512] h (bs.getD 5 0#8)) = true) :
    Executes bs [.avx512] (vI .vpermd (evexOps bs h) h.aaa (h.z == 1#1)) := by
  shuf_evex ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, b0⟩, l0⟩, hl⟩, ok⟩
  all_goals try (exfalso; revert l0; decide)
  all_goals
    vec_sem [hv, EH.vl, nb, imm8_nat, Vec.permV, Vec.permQ, Vec.perm2, Vec.noNarrowBcast, Vec.isBcast, Option.any_some, Option.any_none] at h1
    shuf_evex_run
    refine perm_done hj (by simp [isVl]) (by simp [isShort]) (by decide) (by decide) (by decide) (fun i hi => ?_) (fun i hi => ?_) <;> elems [hr]
theorem ePermq (bs h) (H : ehd bs = some h) (ok : (h.map == 2 && h.pp == 1#2 && h.op == 0x36#8 && h.w && !h.bc && (h.ll == 1 || h.ll == 2) && bs.length == (h.rm bs h.full).fin && evexOk [.avx512] h (bs.getD 5 0#8)) = true) :
    Executes bs [.avx512] (vI .vpermq (evexOps bs h) h.aaa (h.z == 1#1)) := by
  shuf_evex ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, b0⟩, l0⟩, hl⟩, ok⟩
  all_goals try (exfalso; revert l0; decide)
  all_goals
    vec_sem [hv, EH.vl, nb, imm8_nat, Vec.permV, Vec.permQ, Vec.perm2, Vec.noNarrowBcast, Vec.isBcast, Option.any_some, Option.any_none, lane_el, Nat.mul_div_cancel] at h1
    shuf_evex_run
    refine perm64_done hj (by simp [isVl]) (by decide) (by decide) ?_ (fun i hi => ?_) <;> elems [hr]
theorem ePermb (bs h) (H : ehd bs = some h) (ok : (h.map == 2 && h.pp == 1#2 && h.op == 0x8d#8 && !h.w && !h.bc && bs.length == (h.rm bs h.full).fin && evexOk [.avx512, .vbmi] h (bs.getD 5 0#8)) = true) :
    Executes bs [.avx512, .vbmi] (vI .vpermb (evexOps bs h) h.aaa (h.z == 1#1)) := by
  shuf_evex ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, b0⟩, hl⟩, ok⟩
  all_goals
    vec_sem [hv, EH.vl, nb, imm8_nat, Vec.permV, Vec.permQ, Vec.perm2, Vec.noNarrowBcast, Vec.isBcast, Option.any_some, Option.any_none] at h1
    shuf_evex_run
    refine perm_done hj (by simp [isVl]) (by simp [isShort]) (by decide) (by decide) (by decide) (fun i hi => ?_) (fun i hi => ?_) <;> elems [hr]
theorem ePermw (bs h) (H : ehd bs = some h) (ok : (h.map == 2 && h.pp == 1#2 && h.op == 0x8d#8 && h.w && !h.bc && bs.length == (h.rm bs h.full).fin && evexOk [.avx512] h (bs.getD 5 0#8)) = true) :
    Executes bs [.avx512] (vI .vpermw (evexOps bs h) h.aaa (h.z == 1#1)) := by
  shuf_evex ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, b0⟩, hl⟩, ok⟩
  all_goals
    vec_sem [hv, EH.vl, nb, imm8_nat, Vec.permV, Vec.permQ, Vec.perm2, Vec.noNarrowBcast, Vec.isBcast, Option.any_some, Option.any_none] at h1
    shuf_evex_run
    refine perm_done hj (by simp [isVl]) (by simp [isShort]) (by decide) (by decide) (by decide) (fun i hi => ?_) (fun i hi => ?_) <;> elems [hr]

end SailX86
