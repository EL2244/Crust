import SailX86.ArVal
/-! # Comparisons, saturation, sign, products -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

set_option maxHeartbeats 1000000
set_option maxRecDepth 20000
theorem vCmpeqq (bs h) (H : vhd bs = some h) (ok : vexOkBin 2 0x29#8 bs h = true) : Executes bs [] (vI .vpcmpeqq (vexOps bs h)) := by
  vex_bin (binop_spec _ 64 _ ar_e1)
  all_goals val_elems ar_cmpeq ar_cmpeq_same
theorem vCmpgtw (bs h) (H : vhd bs = some h) (ok : vexOkBin 1 0x65#8 bs h = true) : Executes bs [] (vI .vpcmpgtw (vexOps bs h)) := by
  vex_bin (binop_spec _ 16 _ ar_e2)
  all_goals val_elems ar_cmpgt ar_cmpgt_same
theorem vAddusb (bs h) (H : vhd bs = some h) (ok : vexOkBin 1 0xdc#8 bs h = true) : Executes bs [] (vI .vpaddusb (vexOps bs h)) := by
  vex_bin (binop_spec _ 8 _ ar_e3)
  all_goals val_elems ar_sat ar_sat
theorem vSignd (bs h) (H : vhd bs = some h) (ok : vexOkBin 2 0x0a#8 bs h = true) : Executes bs [] (vI .vpsignd (vexOps bs h)) := by
  vex_bin (binop_spec _ 32 _ ar_e4)
  all_goals val_elems ar_sign ar_sign
theorem vMuludq (bs h) (H : vhd bs = some h) (ok : vexOkBin 1 0xf4#8 bs h = true) : Executes bs [] (vI .vpmuludq (vexOps bs h)) := by
  vex_bin (binop_spec _ 64 _ ar_muludq)
  all_goals val_elems ar_add ar_add
theorem vMuldq (bs h) (H : vhd bs = some h) (ok : vexOkBin 2 0x28#8 bs h = true) : Executes bs [] (vI .vpmuldq (vexOps bs h)) := by
  vex_bin (binop_spec _ 64 _ ar_muldq)
  all_goals val_elems ar_add ar_add
theorem eMuludq (bs h) (H : ehd bs = some h) (ok : evexOkBin [.avx512] 1 true 0xf4#8 bs h = true) :
    Executes bs [.avx512] (vI .vpmuludq (evexOps bs h) h.aaa (h.z == 1#1)) := by
  evex_bin (binop_spec _ 64 _ ar_muludq)
  all_goals val_elems ar_add ar_add
theorem eMuldq (bs h) (H : ehd bs = some h) (ok : evexOkBin [.avx512] 2 true 0x28#8 bs h = true) :
    Executes bs [.avx512] (vI .vpmuldq (evexOps bs h) h.aaa (h.z == 1#1)) := by
  evex_bin (binop_spec _ 64 _ ar_muldq)
  all_goals val_elems ar_add ar_add

end SailX86
