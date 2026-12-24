import SailX86.ProductsVal
/-! # Products, minima and maxima by VEX -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
theorem vMullw (bs h) (H : vhd bs = some h) (ok : vexOkBin 1 0xd5#8 bs h = true) : Executes bs [] (vI .vpmullw (vexOps bs h)) := by
  vex_nb (binop_spec _ 16 _ (pe_mullo (by omega)))
  all_goals on_el
theorem vSubusb (bs h) (H : vhd bs = some h) (ok : vexOkBin 1 0xd8#8 bs h = true) : Executes bs [] (vI .vpsubusb (vexOps bs h)) := by
  vex_nb (binop_spec _ 8 _ pe_subus)
  all_goals on_el
theorem vMinub (bs h) (H : vhd bs = some h) (ok : vexOkBin 1 0xda#8 bs h = true) : Executes bs [] (vI .vpminub (vexOps bs h)) := by
  vex_nb (binop_spec _ 8 _ (pe_minU (by omega)))
  all_goals on_el
theorem vMaxub (bs h) (H : vhd bs = some h) (ok : vexOkBin 1 0xde#8 bs h = true) : Executes bs [] (vI .vpmaxub (vexOps bs h)) := by
  vex_nb (binop_spec _ 8 _ (pe_maxU (by omega)))
  all_goals on_el
theorem vMulhuw (bs h) (H : vhd bs = some h) (ok : vexOkBin 1 0xe4#8 bs h = true) : Executes bs [] (vI .vpmulhuw (vexOps bs h)) := by
  vex_nb (binop_spec _ 16 _ pe_mulhu)
  all_goals on_el
theorem vMulhw (bs h) (H : vhd bs = some h) (ok : vexOkBin 1 0xe5#8 bs h = true) : Executes bs [] (vI .vpmulhw (vexOps bs h)) := by
  vex_nb (binop_spec _ 16 _ pe_mulhs)
  all_goals on_el
theorem vMaddwd (bs h) (H : vhd bs = some h) (ok : vexOkBin 1 0xf5#8 bs h = true) : Executes bs [] (vI .vpmaddwd (vexOps bs h)) := by
  vex_nb (binop_spec _ 32 _ pe_maddwd)
  all_goals on_el
theorem vMaddubsw (bs h) (H : vhd bs = some h) (ok : vexOkBin 2 0x04#8 bs h = true) : Executes bs [] (vI .vpmaddubsw (vexOps bs h)) := by
  vex_nb (binop_spec _ 16 _ pe_maddubs)
  all_goals on_el
theorem vMulhrsw (bs h) (H : vhd bs = some h) (ok : vexOkBin 2 0x0b#8 bs h = true) : Executes bs [] (vI .vpmulhrsw (vexOps bs h)) := by
  vex_nb (binop_spec _ 16 _ pe_mulhrs)
  all_goals on_el
theorem vMinuw (bs h) (H : vhd bs = some h) (ok : vexOkBin 2 0x3a#8 bs h = true) : Executes bs [] (vI .vpminuw (vexOps bs h)) := by
  vex_nb (binop_spec _ 16 _ (pe_minU (by omega)))
  all_goals on_el
theorem vMinud (bs h) (H : vhd bs = some h) (ok : vexOkBin 2 0x3b#8 bs h = true) : Executes bs [] (vI .vpminud (vexOps bs h)) := by
  vex_nb (binop_spec _ 32 _ (pe_minU (by omega)))
  all_goals on_el
theorem vMaxuw (bs h) (H : vhd bs = some h) (ok : vexOkBin 2 0x3e#8 bs h = true) : Executes bs [] (vI .vpmaxuw (vexOps bs h)) := by
  vex_nb (binop_spec _ 16 _ (pe_maxU (by omega)))
  all_goals on_el
theorem vMulld (bs h) (H : vhd bs = some h) (ok : vexOkBin 2 0x40#8 bs h = true) : Executes bs [] (vI .vpmulld (vexOps bs h)) := by
  vex_nb (binop_spec _ 32 _ (pe_mullo (by omega)))
  all_goals on_el

end SailX86
