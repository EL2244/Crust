import SailX86.ArBase
/-! # Sums and logic by VEX -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

set_option maxHeartbeats 1000000
set_option maxRecDepth 20000
theorem vAddb (bs h) (H : vhd bs = some h) (ok : vexOkBin 1 0xfc#8 bs h = true) : Executes bs [] (vI .vpaddb (vexOps bs h)) := by
  vex_bin (binop_spec .PB_Add 8 (· + ·) fun _ _ _ => rfl)
  all_goals bin_elems [ar_add]
theorem vAddd (bs h) (H : vhd bs = some h) (ok : vexOkBin 1 0xfe#8 bs h = true) : Executes bs [] (vI .vpaddd (vexOps bs h)) := by
  vex_bin (binop_spec .PB_Add 32 (· + ·) fun _ _ _ => rfl)
  all_goals bin_elems [ar_add]
theorem vSubb (bs h) (H : vhd bs = some h) (ok : vexOkBin 1 0xf8#8 bs h = true) : Executes bs [] (vI .vpsubb (vexOps bs h)) := by
  vex_bin (binop_spec .PB_Sub 8 (· - ·) fun _ _ _ => rfl)
  all_goals bin_elems [ar_sub]
theorem vSubd (bs h) (H : vhd bs = some h) (ok : vexOkBin 1 0xfa#8 bs h = true) : Executes bs [] (vI .vpsubd (vexOps bs h)) := by
  vex_bin (binop_spec .PB_Sub 32 (· - ·) fun _ _ _ => rfl)
  all_goals bin_elems [ar_sub]
theorem vSubq (bs h) (H : vhd bs = some h) (ok : vexOkBin 1 0xfb#8 bs h = true) : Executes bs [] (vI .vpsubq (vexOps bs h)) := by
  vex_bin (binop_spec .PB_Sub 64 (· - ·) fun _ _ _ => rfl)
  all_goals bin_elems [ar_sub]
theorem vAnd (bs h) (H : vhd bs = some h) (ok : vexOkBin 1 0xdb#8 bs h = true) : Executes bs [] (vI .vpand (vexOps bs h)) := by
  vex_bin (ar_and 32)
  all_goals bin_elems [ar_add]
theorem vOr (bs h) (H : vhd bs = some h) (ok : vexOkBin 1 0xeb#8 bs h = true) : Executes bs [] (vI .vpor (vexOps bs h)) := by
  vex_bin (ar_or 32)
  all_goals bin_elems [ar_add]
theorem vXor (bs h) (H : vhd bs = some h) (ok : vexOkBin 1 0xef#8 bs h = true) : Executes bs [] (vI .vpxor (vexOps bs h)) := by
  vex_bin (ar_xor 32)
  all_goals bin_elems [ar_add]

end SailX86
