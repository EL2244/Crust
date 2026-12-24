import SailX86.Vec
/-! # vpaddq -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 400000
set_option maxRecDepth 20000
theorem vexAddq (bs h) (H : vhd bs = some h) (ok : (h.map == 1 && h.pp == 1#2 && h.op == 0xd4#8 && bs.length == (h.rm bs).fin && vexOk [] h.map h.op h.pfx (bs.getD h.k 0#8)) = true) :
    Executes bs [] (vI .vpaddq [.v (reg4 h.r (regF bs h.k)) h.vl, .v h.v h.vl, (h.rm bs).vop h.vl]) := by
  obtain ⟨hv, -, hk⟩ := vhd_lt H
  obtain ⟨r, x, b, w, vl, v, pp, map, op, k⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hl⟩, ok⟩ := ok
  simp only [VH.rm, VH.vl, regF] at *
  generalize hR : rmo x b bs k 1 = R at *
  open_exec
  have hd := reg4_lt r ((bs.getD k 0#8).extractLsb' 3 3)
  rm_cases <;> cases vl
  all_goals
    vec_sem [show v < 32 by omega, nb] at h1
    subst h1
    open_access
    refine vex_spec H hs code p (.inl (by dsimp only; omega)) F ok ?_
    run_rm [] using [binop_spec .PB_Add 64 (· + ·) fun _ _ _ => rfl]
    post_plain
    plain_write
    rw [slice_lanes hj]
    elems [hr]
theorem evexAddq (bs h) (H : ehd bs = some h) (ok : (h.map == 1 && h.pp == 1#2 && h.w && h.op == 0xd4#8 && bs.length == (h.rm bs h.full).fin && evexOk [.avx512] h (bs.getD 5 0#8)) = true) :
    Executes bs [.avx512] (vI .vpaddq [.v (h.reg bs) h.vl, .v h.v h.vl, h.op2 (h.rm bs h.full) h.vl] h.aaa (h.z == 1#1)) := by
  obtain ⟨hv, -, ha8, -⟩ := ehd_lt H
  obtain ⟨r, x, b, rr, z, w, bc, v, ll, aaa, map, pp, op⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hl⟩, ok⟩ := ok
  simp only [EH.rm, EH.reg, regF] at *
  generalize hR : rmo x b bs 5 _ = R at *
  open_exec
  evex_cases
  all_goals
    vec_sem [hv, EH.vl, nb] at h1
    subst h1
    open_access
    refine evex_spec H hs code p F ok ?_
    run_rm [] using [binop_spec .PB_Add 64 (· + ·) fun _ _ _ => rfl]
    post_plain
    masked_write
    rw [slice_lanes hj]
    elems [hr]

end SailX86
