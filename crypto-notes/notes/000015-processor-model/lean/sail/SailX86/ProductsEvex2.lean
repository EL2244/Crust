import SailX86.ProductsVal
/-! # Further products and minima by EVEX -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
theorem eMaddubsw (bs h) (H : ehd bs = some h) (ok : (evexOkBin [.avx512] 2 false 0x04#8 bs h && !h.bc) = true) :
    Executes bs [.avx512] (vI .vpmaddubsw (evexOps bs h) h.aaa (h.z == 1#1)) := by
  evex_nb (binop_spec _ 16 _ pe_maddubs)
  all_goals on_el
theorem eMulhrsw (bs h) (H : ehd bs = some h) (ok : (evexOkBin [.avx512] 2 false 0x0b#8 bs h && !h.bc) = true) :
    Executes bs [.avx512] (vI .vpmulhrsw (evexOps bs h) h.aaa (h.z == 1#1)) := by
  evex_nb (binop_spec _ 16 _ pe_mulhrs)
  all_goals on_el
theorem eMinuw (bs h) (H : ehd bs = some h) (ok : (evexOkBin [.avx512] 2 false 0x3a#8 bs h && !h.bc) = true) :
    Executes bs [.avx512] (vI .vpminuw (evexOps bs h) h.aaa (h.z == 1#1)) := by
  evex_nb (binop_spec _ 16 _ (pe_minU (by omega)))
  all_goals on_el
theorem eMinud (bs h) (H : ehd bs = some h) (ok : (evexOkBin [.avx512] 2 false 0x3b#8 bs h && !h.bc) = true) :
    Executes bs [.avx512] (vI .vpminud (evexOps bs h) h.aaa (h.z == 1#1)) := by
  evex_nb (binop_spec _ 32 _ (pe_minU (by omega)))
  all_goals on_el
theorem eMaxuw (bs h) (H : ehd bs = some h) (ok : (evexOkBin [.avx512] 2 false 0x3e#8 bs h && !h.bc) = true) :
    Executes bs [.avx512] (vI .vpmaxuw (evexOps bs h) h.aaa (h.z == 1#1)) := by
  evex_nb (binop_spec _ 16 _ (pe_maxU (by omega)))
  all_goals on_el
theorem eDpwssd (bs h) (H : ehd bs = some h) (ok : (evexOkBin [.avx512, .vnni] 2 false 0x52#8 bs h && !h.bc) = true) :
    Executes bs [.avx512, .vnni] (vI .vpdpwssd (evexOps bs h) h.aaa (h.z == 1#1)) := by
  evex_nb (ternop_spec _ 32 _ pe_dpw)
  all_goals on_el
theorem pr_bcast32 {m : MemOp} {mem : Mem} {j : Nat} (hb : m.bcast = true) : (Vec.el (.mem m) 32 j).eval sym nx reg (mem.word a 4) = (rdMem mem a 4).setWidth 64 := by
  have c : j * 32 % 64 = 0 ∨ j * 32 % 64 = 32 := by omega
  simp (disch := omega) only [Vec.el, Vec.lane, hb, if_true, if_false, Nat.reduceEqDiff, ours]
  generalize rdMem mem a 4 = y
  congr 1
  ext i hi; have := BitVec.getLsbD_of_ge y
  rcases c with e | e <;> simp [e, ← BitVec.getLsbD_eq_getElem, hi] <;> grind
theorem eMulld (bs h) (H : ehd bs = some h) (ok : evexOkBin [.avx512] 2 false 0x40#8 bs h = true) :
    Executes bs [.avx512] (vI .vpmulld (evexOps bs h) h.aaa (h.z == 1#1)) := by
  evex_bin (binop_spec _ 32 _ (pe_mullo (by omega)))
  all_goals
    try rw [eval_op2, pr_bcast32 rfl]
    on_el

end SailX86
