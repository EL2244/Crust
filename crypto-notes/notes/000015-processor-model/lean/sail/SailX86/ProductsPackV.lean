import SailX86.ProductsPack
/-! # Packing with saturation by VEX -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option hygiene false in
macro "vex_pack " u:term:max l:term:max : tactic => `(tactic| (
  obtain ⟨hv, -, hk⟩ := vhd_lt H
  obtain ⟨r, x, b, w, vl, v, pp, map, op, k⟩ := h
  simp only [vexOkBin, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hl⟩, ok⟩ := ok
  simp only [vexOps, VH.rm, VH.vl, regF] at *
  generalize hR : rmo x b bs k 1 = R at *
  open_exec
  have hd := reg4_lt r ((bs.getD k 0#8).extractLsb' 3 3)
  rm_cases <;> cases vl
  all_goals
    vec_sem [show v < 32 by omega, nb, Vec.packSs, Vec.packUs, Vec.isBcast, Option.any_some, Option.any_none] at h1
    subst h1
    open_access
    refine vex_spec H hs code p (.inl (by dsimp only; omega)) F ok ?_
    run_rm [] using [$u]
    post_plain
    plain_write
    rw [slice_lanes hj, packed]
    refine $l ?_
    split <;> elems [hr]))
theorem vPacksswb (bs h) (H : vhd bs = some h) (ok : vexOkBin 1 0x63#8 bs h = true) : Executes bs [] (vI .vpacksswb (vexOps bs h)) := by
  vex_pack (pack_spec8 .PN_SatS (fun _ => sat_s) fun _ _ _ => rfl) our_s8
theorem vPackuswb (bs h) (H : vhd bs = some h) (ok : vexOkBin 1 0x67#8 bs h = true) : Executes bs [] (vI .vpackuswb (vexOps bs h)) := by
  vex_pack (pack_spec8 .PN_SatSU (fun _ => sat_su) fun _ _ _ => rfl) our_u8
theorem vPackssdw (bs h) (H : vhd bs = some h) (ok : vexOkBin 1 0x6b#8 bs h = true) : Executes bs [] (vI .vpackssdw (vexOps bs h)) := by
  vex_pack (pack_spec16 .PN_SatS (fun _ => sat_s) fun _ _ _ => rfl) our_s16
theorem vPackusdw (bs h) (H : vhd bs = some h) (ok : vexOkBin 2 0x2b#8 bs h = true) : Executes bs [] (vI .vpackusdw (vexOps bs h)) := by
  vex_pack (pack_spec16 .PN_SatSU (fun _ => sat_su) fun _ _ _ => rfl) our_u16

end SailX86
