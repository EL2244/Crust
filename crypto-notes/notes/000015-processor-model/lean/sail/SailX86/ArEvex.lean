import SailX86.ArBase
/-! # Differences and logic by EVEX -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

set_option maxHeartbeats 1000000
set_option maxRecDepth 20000
theorem eSubq (bs h) (H : ehd bs = some h) (ok : evexOkBin [.avx512] 1 true 0xfb#8 bs h = true) :
    Executes bs [.avx512] (vI .vpsubq (evexOps bs h) h.aaa (h.z == 1#1)) := by
  evex_bin (binop_spec .PB_Sub 64 (· - ·) fun _ _ _ => rfl)
  all_goals bin_elems [ar_sub]
theorem eAndq (bs h) (H : ehd bs = some h) (ok : evexOkBin [.avx512] 1 true 0xdb#8 bs h = true) :
    Executes bs [.avx512] (vI .vpandq (evexOps bs h) h.aaa (h.z == 1#1)) := by
  evex_bin (ar_and 64)
  all_goals bin_elems [ar_add]
theorem eOrq (bs h) (H : ehd bs = some h) (ok : evexOkBin [.avx512] 1 true 0xeb#8 bs h = true) :
    Executes bs [.avx512] (vI .vporq (evexOps bs h) h.aaa (h.z == 1#1)) := by
  evex_bin (ar_or 64)
  all_goals bin_elems [ar_add]
theorem eXorq (bs h) (H : ehd bs = some h) (ok : evexOkBin [.avx512] 1 true 0xef#8 bs h = true) :
    Executes bs [.avx512] (vI .vpxorq (evexOps bs h) h.aaa (h.z == 1#1)) := by
  evex_bin (ar_xor 64)
  all_goals bin_elems [ar_add]

end SailX86
