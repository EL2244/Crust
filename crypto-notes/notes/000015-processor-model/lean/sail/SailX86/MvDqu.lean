import SailX86.MvBase
/-! # vmovdqu, vmovdqa -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000
attribute [local ours] mv_ne
theorem vexDquLoad (bs h) (H : vhd bs = some h)
    (ok : (h.map == 1 && h.pp == 2#2 && h.op == 0x6f#8 && h.v == 0 && bs.length == (h.rm bs).fin && vexOk [] h.map h.op h.pfx (bs.getD h.k 0#8)) = true) :
    Executes bs [] (vI .vmovdqu [.v (reg4 h.r (regF bs h.k)) h.vl, (h.rm bs).vop h.vl]) := by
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
    vec_sem [nb, reg4_lt, Vec.move, Vec.bitW, Vec.isBcast, Option.any_some, Option.any_none, ite_self] at h1
    subst h1
    open_access
    skip
    refine vex_spec H hs code p (.inl (by dsimp only; omega)) F ok ?_
    run_rm []
    post_plain
    plain_write
    elems [hr]
theorem vexDqaLoad (bs h) (H : vhd bs = some h)
    (ok : (h.map == 1 && h.pp == 1#2 && h.op == 0x6f#8 && h.v == 0 && (h.rm bs).isReg == true && bs.length == (h.rm bs).fin && vexOk [] h.map h.op h.pfx (bs.getD h.k 0#8)) = true) :
    Executes bs [] (vI .vmovdqa [.v (reg4 h.r (regF bs h.k)) h.vl, (h.rm bs).vop h.vl]) := by
  obtain ⟨hv, -, hk⟩ := vhd_lt H
  obtain ⟨r, x, b, w, vl, v, pp, map, op, k⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hreg⟩, hl⟩, ok⟩ := ok
  simp only [VH.rm, VH.vl, regF] at *
  generalize hR : rmo x b bs k 1 = R at *
  open_exec
  have hd := reg4_lt r ((bs.getD k 0#8).extractLsb' 3 3)
  rm_cases <;> (try (cases hreg; done)) <;> cases vl
  all_goals
    skip
    vec_sem [nb, reg4_lt, Vec.move, Vec.bitW, Vec.isBcast, Option.any_some, Option.any_none, ite_self] at h1
    subst h1
    open_access
    skip
    refine vex_spec H hs code p (.inl (by dsimp only; omega)) F ok ?_
    run_rm []
    post_plain
    plain_write
    elems [hr]
theorem vexDquStore (bs h) (H : vhd bs = some h)
    (ok : (h.map == 1 && h.pp == 2#2 && h.op == 0x7f#8 && h.v == 0 && bs.length == (h.rm bs).fin && vexOk [] h.map h.op h.pfx (bs.getD h.k 0#8)) = true) :
    Executes bs [] (vI .vmovdqu [(h.rm bs).vop h.vl, .v (reg4 h.r (regF bs h.k)) h.vl]) := by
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
    vec_sem [nb, reg4_lt, Vec.move, Vec.bitW, Vec.isBcast, Option.any_some, Option.any_none, ite_self] at h1
    subst h1
    open_access
    skip
    refine vex_spec H hs code p (.inl (by dsimp only; omega)) F ok ?_
    run_rm []
    first
    | post_plain; plain_write; elems [hr]
    | post_store
      · rw [List.map_map]; exact mv_words (fun i hi => by simp only [Function.comp, Vec.pack, if_true]; elems [hr]) (by omega)
      · sail_inv
theorem vexDqaStore (bs h) (H : vhd bs = some h)
    (ok : (h.map == 1 && h.pp == 1#2 && h.op == 0x7f#8 && h.v == 0 && (h.rm bs).isReg == true && bs.length == (h.rm bs).fin && vexOk [] h.map h.op h.pfx (bs.getD h.k 0#8)) = true) :
    Executes bs [] (vI .vmovdqa [(h.rm bs).vop h.vl, .v (reg4 h.r (regF bs h.k)) h.vl]) := by
  obtain ⟨hv, -, hk⟩ := vhd_lt H
  obtain ⟨r, x, b, w, vl, v, pp, map, op, k⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hreg⟩, hl⟩, ok⟩ := ok
  simp only [VH.rm, VH.vl, regF] at *
  generalize hR : rmo x b bs k 1 = R at *
  open_exec
  have hd := reg4_lt r ((bs.getD k 0#8).extractLsb' 3 3)
  rm_cases <;> (try (cases hreg; done)) <;> cases vl
  all_goals
    skip
    vec_sem [nb, reg4_lt, Vec.move, Vec.bitW, Vec.isBcast, Option.any_some, Option.any_none, ite_self] at h1
    subst h1
    open_access
    skip
    refine vex_spec H hs code p (.inl (by dsimp only; omega)) F ok ?_
    run_rm []
    post_plain
    plain_write
    elems [hr]
theorem evexDqu64Load (bs h) (H : ehd bs = some h)
    (ok : (h.map == 1 && h.pp == 2#2 && h.op == 0x6f#8 && h.w == true && h.v == 0 && h.bc == false && bs.length == (h.rm bs h.full).fin && evexOk [.avx512] h (bs.getD 5 0#8)) = true) :
    Executes bs [.avx512] (vI .vmovdqu64 [.v (h.reg bs) h.vl, h.op2 (h.rm bs h.full) h.vl] h.aaa (h.z == 1#1)) := by
  obtain ⟨hv, -, ha8, -⟩ := ehd_lt H
  obtain ⟨r, x, b, rr, z, w, bc, v, ll, aaa, map, pp, op⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hl⟩, ok⟩ := ok
  simp only [EH.rm, EH.reg, regF] at *
  generalize hR : rmo x b bs 5 _ = R at *
  open_exec
  rcases evex_ll ok with rfl | rfl | rfl <;> rm_cases <;> (try simp only [EH.full, seval, if_true, if_false, Bool.false_eq_true] at hR)
  all_goals
    skip
    vec_sem [EH.vl, nb, reg4_lt, Vec.move, Vec.bitW, Vec.isBcast, Option.any_some, Option.any_none, ite_self] at h1
    subst h1
    open_access
    skip
    refine evex_spec H hs code p F ok ?_
    run_rm []
    post_plain
    masked_write
    elems [hr]
theorem evexDqa64Load (bs h) (H : ehd bs = some h)
    (ok : (h.map == 1 && h.pp == 1#2 && h.op == 0x6f#8 && h.w == true && h.v == 0 && h.bc == false && (h.rm bs h.full).isReg == true && bs.length == (h.rm bs h.full).fin && evexOk [.avx512] h (bs.getD 5 0#8)) = true) :
    Executes bs [.avx512] (vI .vmovdqa64 [.v (h.reg bs) h.vl, h.op2 (h.rm bs h.full) h.vl] h.aaa (h.z == 1#1)) := by
  obtain ⟨hv, -, ha8, -⟩ := ehd_lt H
  obtain ⟨r, x, b, rr, z, w, bc, v, ll, aaa, map, pp, op⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hreg⟩, hl⟩, ok⟩ := ok
  simp only [EH.rm, EH.reg, regF] at *
  generalize hR : rmo x b bs 5 _ = R at *
  open_exec
  rcases evex_ll ok with rfl | rfl | rfl <;> rm_cases <;> (try (cases hreg; done)) <;> (try simp only [EH.full, seval, if_true, if_false, Bool.false_eq_true] at hR)
  all_goals
    skip
    vec_sem [EH.vl, nb, reg4_lt, Vec.move, Vec.bitW, Vec.isBcast, Option.any_some, Option.any_none, ite_self] at h1
    subst h1
    open_access
    skip
    refine evex_spec H hs code p F ok ?_
    run_rm []
    post_plain
    masked_write
    elems [hr]
theorem evexDqu16Load (bs h) (H : ehd bs = some h)
    (ok : (h.map == 1 && h.pp == 3#2 && h.op == 0x6f#8 && h.w == true && h.v == 0 && h.bc == false && bs.length == (h.rm bs h.full).fin && evexOk [.avx512] h (bs.getD 5 0#8) && h.aaa != 0) = true) :
    Executes bs [.avx512] (vI .vmovdqu16 [.v (h.reg bs) h.vl, h.op2 (h.rm bs h.full) h.vl] h.aaa (h.z == 1#1)) := by
  obtain ⟨hv, -, ha8, -⟩ := ehd_lt H
  obtain ⟨r, x, b, rr, z, w, bc, v, ll, aaa, map, pp, op⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at ok
  obtain ⟨ok, hna⟩ := ok
  obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hl⟩, ok⟩ := ok
  simp only [EH.rm, EH.reg, regF] at *
  generalize hR : rmo x b bs 5 _ = R at *
  open_exec
  rcases evex_ll ok with rfl | rfl | rfl <;> rm_cases <;> (try simp only [EH.full, seval, if_true, if_false, Bool.false_eq_true] at hR)
  all_goals
    have na : aaa ≠ 0 := hna
    vec_sem [EH.vl, nb, reg4_lt, Vec.move, Vec.bitW, Vec.isBcast, Option.any_some, Option.any_none, ite_self, show (if aaa = 0 then 64 else 16) = 16 from if_neg na] at h1
    subst h1
    open_access
    skip
    refine evex_spec H hs code p F ok ?_
    run_rm []
    post_plain
    masked_write
    elems [hr]
theorem evexDqu64Store (bs h) (H : ehd bs = some h)
    (ok : (h.map == 1 && h.pp == 2#2 && h.op == 0x7f#8 && h.w == true && h.v == 0 && h.bc == false && h.z == 0#1 && (h.rm bs h.full).isReg == false && bs.length == (h.rm bs h.full).fin && evexOk [.avx512] h (bs.getD 5 0#8)) = true) :
    Executes bs [.avx512] (vI .vmovdqu64 [h.op2 (h.rm bs h.full) h.vl, .v (h.reg bs) h.vl] h.aaa false) := by
  obtain ⟨hv, -, ha8, -⟩ := ehd_lt H
  obtain ⟨r, x, b, rr, z, w, bc, v, ll, aaa, map, pp, op⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hreg⟩, hl⟩, ok⟩ := ok
  simp only [EH.rm, EH.reg, regF] at *
  generalize hR : rmo x b bs 5 _ = R at *
  open_exec
  rcases evex_ll ok with rfl | rfl | rfl <;> rm_cases <;> (try (cases hreg; done)) <;> (try simp only [EH.full, seval, if_true, if_false, Bool.false_eq_true] at hR) <;> by_cases na : aaa = 0
  all_goals
    skip
    vec_sem [EH.vl, nb, reg4_lt, Vec.move, Vec.bitW, Vec.isBcast, Option.any_some, Option.any_none, ite_self, na] at h1
    subst h1
    open_access
    skip
    refine evex_spec H hs code p F ok ?_
    run_rm [] using [maskedStore' T s.mem a _ _ rfl c (by omega)]
    post_mstore
    rw [List.map_map]; refine mv_mwords (fun i hi => ?_) (by omega)
    simp only [Function.comp, Vec.pack, if_true, Z_def, kmask, na, if_false, Vec.kbit, BitVec.getLsbD_allOnes, show i < 64 by omega, decide_true]
    elems [hr]
    unfold Z; first | with_reducible_and_instances rfl | (rw [hr.k _ ha8, bit]; cases (K σ aaa).getLsbD i <;> rfl)

end SailX86
