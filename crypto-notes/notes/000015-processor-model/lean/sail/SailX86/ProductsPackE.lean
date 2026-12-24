import SailX86.ProductsPack
/-! # Packing with saturation by EVEX -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option hygiene false in
macro "evex_pack " u:term:max l:term:max : tactic => `(tactic| (
  obtain ⟨hv, -, ha8, -⟩ := ehd_lt H
  obtain ⟨r, x, b, rr, z, w, bc, v, ll, aaa, map, pp, op⟩ := h
  simp only [evexOkBin, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hl⟩, ok⟩, rfl⟩ := ok
  simp only [evexOps, EH.rm, EH.reg, regF] at *
  generalize hR : rmo x b bs 5 _ = R at *
  open_exec
  rcases evex_ll ok with rfl | rfl | rfl <;> rm_cases <;> simp only [EH.full, seval, if_true, if_false, Bool.false_eq_true] at hR
  all_goals
    vec_sem [hv, EH.vl, nb, reg5_lt, Vec.packSs, Vec.packUs, Vec.isBcast, Option.any_some, Option.any_none] at h1
    subst h1
    open_access
    refine evex_spec H hs code p F ok ?_
    run_rm [] using [$u]
    post_plain
    first | masked_write | (rw [← BitVec.setWidth_eq (kmask _ aaa)]; masked_write)
    rw [slice_lanes hj, packed]
    refine $l ?_
    split <;> elems [hr]))
theorem ePacksswb (bs h) (H : ehd bs = some h) (ok : (evexOkBin [.avx512] 1 false 0x63#8 bs h && !h.bc) = true) :
    Executes bs [.avx512] (vI .vpacksswb (evexOps bs h) h.aaa (h.z == 1#1)) := by
  evex_pack (pack_spec8 .PN_SatS (fun _ => sat_s) fun _ _ _ => rfl) our_s8
theorem ePackuswb (bs h) (H : ehd bs = some h) (ok : (evexOkBin [.avx512] 1 false 0x67#8 bs h && !h.bc) = true) :
    Executes bs [.avx512] (vI .vpackuswb (evexOps bs h) h.aaa (h.z == 1#1)) := by
  evex_pack (pack_spec8 .PN_SatSU (fun _ => sat_su) fun _ _ _ => rfl) our_u8
theorem ePackusdw (bs h) (H : ehd bs = some h) (ok : (evexOkBin [.avx512] 2 false 0x2b#8 bs h && !h.bc) = true) :
    Executes bs [.avx512] (vI .vpackusdw (evexOps bs h) h.aaa (h.z == 1#1)) := by
  evex_pack (pack_spec16 .PN_SatSU (fun _ => sat_su) fun _ _ _ => rfl) our_u16

end SailX86
