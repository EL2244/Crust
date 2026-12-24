import SailX86.MvBase
/-! # vpmovzx, vpmovsx, vmovshdup -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000
theorem widen_eq {vl n s d : Nat} (sg : Bool) (a : BitVec n) (s0 : 0 < s) (d0 : 0 < d) : packed_widen_unop (vl := vl) (if sg then .PW_SignExtend else .PW_ZeroExtend) s d a =
    lanes vl d fun j => if sg then (a.extractLsb' (j * s) s).signExtend d else (a.extractLsb' (j * s) s).setWidth d := by
  unfold packed_widen_unop
  simp only [Id.run, bind_pure_comp, map_pure, bind_pure, pure_bind]
  refine id_lanes _ (count_nat _) fun r j _ => ?_
  have e : ((j : Int) * s + s - 1).toNat - ((j : Int) * s).toNat + 1 = s := by rw [← Int.natCast_mul]; omega
  have x (w) (h : w = s) (y : BitVec w) (hy : y.setWidth s = a.extractLsb' (j * s) s) : y.signExtend d = (a.extractLsb' (j * s) s).signExtend d ∧ y.setWidth d = (a.extractLsb' (j * s) s).setWidth d := by
    subst h; rw [← hy, BitVec.setWidth_eq]; exact ⟨rfl, rfl⟩
  have y := x _ e _ (extract_sym a e)
  refine Eq.trans ?_ (update_elem r d0 _ rfl rfl)
  cases sg
  · exact congrArg (fun v : BitVec d => Sail.BitVec.updateSubrange r _ _ (v.setWidth _)) y.2
  · exact congrArg (fun v : BitVec d => Sail.BitVec.updateSubrange r _ _ (v.setWidth _)) y.1
theorem widen_z {vl n s d : Nat} (a : BitVec n) (s0 : 0 < s) (d0 : 0 < d) : packed_widen_unop (vl := vl) .PW_ZeroExtend s d a = lanes vl d fun j => (a.extractLsb' (j * s) s).setWidth d := widen_eq false a s0 d0
theorem widen_s {vl n s d : Nat} (a : BitVec n) (s0 : 0 < s) (d0 : 0 < d) : packed_widen_unop (vl := vl) .PW_SignExtend s d a = lanes vl d fun j => (a.extractLsb' (j * s) s).signExtend d := widen_eq true a s0 d0
theorem mv_max128 : max 128 64 = 128 ∧ max 128 32 = 128 := by decide
theorem vexWideZbd (bs h) (H : vhd bs = some h)
    (ok : (h.map == 2 && h.pp == 1#2 && h.op == 0x31#8 && h.v == 0 && bs.length == (h.rm bs).fin && vexOk [] h.map h.op h.pfx (bs.getD h.k 0#8)) = true) :
    Executes bs [] (vI .vpmovzxbd [.v (reg4 h.r (regF bs h.k)) h.vl, (h.rm bs).vop 128]) := by
  obtain ⟨hv, -, hk⟩ := vhd_lt H
  obtain ⟨r, x, b, w, vl, v, pp, map, op, k⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hl⟩, ok⟩ := ok
  simp only [VH.rm, VH.vl, regF] at *
  generalize hR : rmo x b bs k 1 = R at *
  open_exec
  have hd := reg4_lt r ((bs.getD k 0#8).extractLsb' 3 3)
  rm_cases <;> cases vl
  all_goals
    skip
    vec_sem [nb, reg4_lt, Vec.widen, Vec.isBcast, Option.any_none, Option.any_some, mv_max128, ite_self] at h1
    subst h1
    open_access
    skip
    refine vex_spec H hs code p (.inl (by dsimp only; omega)) F ok ?_
    run_rm [widen_z, widen_s]
    post_plain
    plain_write
    rw [slice_lanes hj]
    elems [hr]
    all_goals simp (disch := omega) only [sail_simp, seval, mv_twice, BitVec.setWidth_eq, Nat.zero_add]
theorem vexWideZwq (bs h) (H : vhd bs = some h)
    (ok : (h.map == 2 && h.pp == 1#2 && h.op == 0x34#8 && h.v == 0 && bs.length == (h.rm bs).fin && vexOk [] h.map h.op h.pfx (bs.getD h.k 0#8)) = true) :
    Executes bs [] (vI .vpmovzxwq [.v (reg4 h.r (regF bs h.k)) h.vl, (h.rm bs).vop 128]) := by
  obtain ⟨hv, -, hk⟩ := vhd_lt H
  obtain ⟨r, x, b, w, vl, v, pp, map, op, k⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hl⟩, ok⟩ := ok
  simp only [VH.rm, VH.vl, regF] at *
  generalize hR : rmo x b bs k 1 = R at *
  open_exec
  have hd := reg4_lt r ((bs.getD k 0#8).extractLsb' 3 3)
  rm_cases <;> cases vl
  all_goals
    skip
    vec_sem [nb, reg4_lt, Vec.widen, Vec.isBcast, Option.any_none, Option.any_some, mv_max128, ite_self] at h1
    subst h1
    open_access
    skip
    refine vex_spec H hs code p (.inl (by dsimp only; omega)) F ok ?_
    run_rm [widen_z, widen_s]
    post_plain
    plain_write
    rw [slice_lanes hj]
    elems [hr]
    all_goals simp (disch := omega) only [sail_simp, seval, mv_twice, BitVec.setWidth_eq, Nat.zero_add]
theorem vexWideSwq (bs h) (H : vhd bs = some h)
    (ok : (h.map == 2 && h.pp == 1#2 && h.op == 0x24#8 && h.v == 0 && bs.length == (h.rm bs).fin && vexOk [] h.map h.op h.pfx (bs.getD h.k 0#8)) = true) :
    Executes bs [] (vI .vpmovsxwq [.v (reg4 h.r (regF bs h.k)) h.vl, (h.rm bs).vop 128]) := by
  obtain ⟨hv, -, hk⟩ := vhd_lt H
  obtain ⟨r, x, b, w, vl, v, pp, map, op, k⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hl⟩, ok⟩ := ok
  simp only [VH.rm, VH.vl, regF] at *
  generalize hR : rmo x b bs k 1 = R at *
  open_exec
  have hd := reg4_lt r ((bs.getD k 0#8).extractLsb' 3 3)
  rm_cases <;> cases vl
  all_goals
    skip
    vec_sem [nb, reg4_lt, Vec.widen, Vec.isBcast, Option.any_none, Option.any_some, mv_max128, ite_self] at h1
    subst h1
    open_access
    skip
    refine vex_spec H hs code p (.inl (by dsimp only; omega)) F ok ?_
    run_rm [widen_z, widen_s]
    post_plain
    plain_write
    rw [slice_lanes hj]
    elems [hr]
    all_goals simp (disch := omega) only [sail_simp, seval, mv_twice, BitVec.setWidth_eq, Nat.zero_add]
theorem vexShdup (bs h) (H : vhd bs = some h)
    (ok : (h.map == 1 && h.pp == 2#2 && h.op == 0x16#8 && h.v == 0 && bs.length == (h.rm bs).fin && vexOk [] h.map h.op h.pfx (bs.getD h.k 0#8)) = true) :
    Executes bs [] (vI .vmovshdup [.v (reg4 h.r (regF bs h.k)) h.vl, (h.rm bs).vop h.vl]) := by
  obtain ⟨hv, -, hk⟩ := vhd_lt H
  obtain ⟨r, x, b, w, vl, v, pp, map, op, k⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hl⟩, ok⟩ := ok
  simp only [VH.rm, VH.vl, regF] at *
  generalize hR : rmo x b bs k 1 = R at *
  open_exec
  have hd := reg4_lt r ((bs.getD k 0#8).extractLsb' 3 3)
  rm_cases <;> cases vl
  all_goals
    skip
    vec_sem [nb, reg4_lt] at h1
    subst h1
    open_access
    skip
    refine vex_spec H hs code p (.inl (by dsimp only; omega)) F ok ?_
    run_rm []
    post_plain
    plain_write
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | omega | (simp only [seval]; elems [hr]; simp (disch := omega) only [slice_update_same, slice_update_other, sail_simp, seval])

end SailX86
