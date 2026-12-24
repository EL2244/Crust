import SailX86.ProductsVal
/-! # Products of words, minima and maxima of bytes by EVEX -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
theorem eMullw (bs h) (H : ehd bs = some h) (ok : (evexOkBin [.avx512] 1 false 0xd5#8 bs h && !h.bc) = true) :
    Executes bs [.avx512] (vI .vpmullw (evexOps bs h) h.aaa (h.z == 1#1)) := by
  evex_nb (binop_spec _ 16 _ (pe_mullo (by omega)))
  all_goals on_el
theorem eSubusb (bs h) (H : ehd bs = some h) (ok : (evexOkBin [.avx512] 1 false 0xd8#8 bs h && !h.bc) = true) :
    Executes bs [.avx512] (vI .vpsubusb (evexOps bs h) h.aaa (h.z == 1#1)) := by
  evex_nb (binop_spec _ 8 _ pe_subus)
  all_goals on_el
theorem eMinub (bs h) (H : ehd bs = some h) (ok : (evexOkBin [.avx512] 1 false 0xda#8 bs h && !h.bc) = true) :
    Executes bs [.avx512] (vI .vpminub (evexOps bs h) h.aaa (h.z == 1#1)) := by
  evex_nb (binop_spec _ 8 _ (pe_minU (by omega)))
  all_goals on_el
theorem eMaxub (bs h) (H : ehd bs = some h) (ok : (evexOkBin [.avx512] 1 false 0xde#8 bs h && !h.bc) = true) :
    Executes bs [.avx512] (vI .vpmaxub (evexOps bs h) h.aaa (h.z == 1#1)) := by
  evex_nb (binop_spec _ 8 _ (pe_maxU (by omega)))
  all_goals on_el
theorem eMulhuw (bs h) (H : ehd bs = some h) (ok : (evexOkBin [.avx512] 1 false 0xe4#8 bs h && !h.bc) = true) :
    Executes bs [.avx512] (vI .vpmulhuw (evexOps bs h) h.aaa (h.z == 1#1)) := by
  evex_nb (binop_spec _ 16 _ pe_mulhu)
  all_goals on_el
theorem eMulhw (bs h) (H : ehd bs = some h) (ok : (evexOkBin [.avx512] 1 false 0xe5#8 bs h && !h.bc) = true) :
    Executes bs [.avx512] (vI .vpmulhw (evexOps bs h) h.aaa (h.z == 1#1)) := by
  evex_nb (binop_spec _ 16 _ pe_mulhs)
  all_goals on_el
theorem eMaddwd (bs h) (H : ehd bs = some h) (ok : (evexOkBin [.avx512] 1 false 0xf5#8 bs h && !h.bc) = true) :
    Executes bs [.avx512] (vI .vpmaddwd (evexOps bs h) h.aaa (h.z == 1#1)) := by
  evex_nb (binop_spec _ 32 _ pe_maddwd)
  all_goals on_el

end SailX86
