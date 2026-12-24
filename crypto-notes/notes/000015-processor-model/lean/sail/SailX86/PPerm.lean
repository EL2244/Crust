import SailX86.PShift
/-! # vpermq, vpshufd, vpunpck, vpermd, vpermi2q, vpermt2q, vpshufb -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 800000
set_option maxRecDepth 20000
theorem getD_left {a b : List Src} (h : i < a.length) : (a ++ b).getD i c = a.getD i c := by simp only [List.getD, List.getElem?_append_left h]
theorem getD_right {a b : List Src} (h : a.length ≤ i) : (a ++ b).getD i c = b.getD (i - a.length) c := by simp only [List.getD, List.getElem?_append_right h]
theorem perm2_ours {n j : Nat} {o1 o2 : Operand} {x : E} (s t : BitVec n) (v : W) (hn : n = 128 ∨ n = 256 ∨ n = 512) (hx : x.eval sym nx reg ld = v)
    (h1 : ∀ i < n / 64, (Vec.el o1 64 i).eval sym nx reg ld = s.extractLsb' (i * 64) 64) (h2 : ∀ i < n / 64, (Vec.el o2 64 i).eval sym nx reg ld = t.extractLsb' (i * 64) 64) (c : Nat) (hc : c = n / 64) (e : Nat) (he : e = (n / 64).log2 + 1) :
    ((Vec.pick (Vec.table o1 c ++ Vec.table o2 c) 64 x (j * 64 % 64) e).eval sym nx reg ld).setWidth 64 =
      (if n / 64 ≤ v.toNat % (2 * (n / 64)) then t else s).extractLsb' (v.toNat % (2 * (n / 64)) % (n / 64) * 64) 64 := by
  subst hc he
  have p : 2 ^ ((n / 64).log2 + 1) = 2 * (n / 64) ∧ (n / 64).log2 + 1 ≤ 64 ∧ 0 < n / 64 := by rcases hn with rfl | rfl | rfl <;> decide
  simp only [Vec.pick, if_true, eval_sel, ours, hx, nat_ext _ _ _ p.2.1, Nat.mul_mod_left, Nat.shiftRight_zero, p.1, BitVec.setWidth_eq]
  have := Nat.mod_lt v.toNat (show 0 < 2 * (n / 64) by omega)
  generalize v.toNat % (2 * (n / 64)) = i at *
  split
  · rw [getD_right (by rw [length_table]; omega), length_table, eval_table (sym := sym) (nx := nx) _ (by omega), h2 _ (by omega), Nat.mod_eq_sub_mod ‹_›, Nat.mod_eq_of_lt (by omega)]
  · rw [getD_left (by rw [length_table]; omega), eval_table (sym := sym) (nx := nx) _ (by omega), h1 _ (by omega), Nat.mod_eq_of_lt (by omega)]
theorem perm2_done {n j c e : Nat} {o1 o2 : Operand} {x : E} {s t y : BitVec n} (hj : j < n / 64) (hn : n = 128 ∨ n = 256 ∨ n = 512) (hc : c = n / 64) (he : e = (n / 64).log2 + 1)
    (hx : x.eval sym nx reg ld = y.extractLsb' (j * 64) 64) (h1 : ∀ i < n / 64, (Vec.el o1 64 i).eval sym nx reg ld = s.extractLsb' (i * 64) 64) (h2 : ∀ i < n / 64, (Vec.el o2 64 i).eval sym nx reg ld = t.extractLsb' (i * 64) 64) :
    ((Vec.pick (Vec.table o1 c ++ Vec.table o2 c) 64 x (j * 64 % 64) e).eval sym nx reg ld).setWidth 64 = (packed_permute2 64 s t y).extractLsb' (j * 64) 64 := by
  rw [slice_permute2 _ _ _ (by decide) hj]; exact perm2_ours s t _ hn hx h1 h2 c hc e he
theorem permd_ours {j : Nat} {o : Operand} {a : Nat} (s x : BitVec 256) (hj : j < 8) (h : ∀ i < 4, (Vec.el o 64 i).eval sym nx reg ld = s.extractLsb' (i * 64) 64)
    (hx : ∀ i < 4, (Vec.el (.v a 256) 64 i).eval sym nx reg ld = x.extractLsb' (i * 64) 64) :
    ((Vec.pick (Vec.table o 4) 32 (Vec.lane (.v a 256) 32 (j * 32 / 64)) (j * 32 % 64) (Nat.log2 8)).eval sym nx reg ld).setWidth 32 = s.extractLsb' ((x.extractLsb' (j * 32) 32).toNat % (256 / 32) * 32) 32 := by
  rw [show Nat.log2 8 = 3 by decide, eval_pick (y := s) (.inl ⟨rfl, rfl⟩) fun i hi => by rw [eval_table (sym := sym) (nx := nx) _ (by omega), h i (by omega)]]
  rw [show Vec.lane (.v a 256) 32 (j * 32 / 64) = Vec.el (.v a 256) 64 (j * 32 / 64) from rfl, hx _ (by omega), ← nat_ext _ _ _ (by omega), slice_slice _ (by omega),
    show j * 32 / 64 * 64 + j * 32 % 64 = j * 32 by omega]
  congr 2; simp only [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat]; omega
theorem shufb_ours {n j : Nat} {a : Nat} {o : Operand} (s c : BitVec n) (hn : n = 128 ∨ n = 256 ∨ n = 512) (hj : j < n / 8) (h : ∀ i < n / 64, (Vec.el (.v a n) 64 i).eval sym nx reg ld = s.extractLsb' (i * 64) 64)
    (hc : ∀ i < n / 64, (Vec.el o 64 i).eval sym nx reg ld = c.extractLsb' (i * 64) 64) :
    ((E.mux ((Vec.el o 64 (j / 8)).ext (j % 8 * 8 + 7) 1) Vec.zero (Vec.pick (((Vec.table (.v a n) 8).drop (j / 16 * 2)).take 2) 8 (Vec.el o 64 (j / 8)) (j % 8 * 8) 4)).eval sym nx reg ld).setWidth 8 =
      (lanes n 128 fun i => pshufb (s.extractLsb' (i * 128) 128) (c.extractLsb' (i * 128) 128)).extractLsb' (j * 8) 8 := by
  have b : j / 16 < n / 128 ∧ j / 8 < n / 64 ∧ j / 16 * 2 + 1 < n / 64 ∧ n / 64 ≤ 8 := by omega
  rw [show j * 8 = j / 16 * 128 + j % 16 * 8 by omega, ← slice_slice (m := 128) _ (by omega), slice_lanes b.1, pshufb_eq, slice_lanes (by omega)]
  simp only [eval_mux, eval_ext, hc _ b.2.1, bit, apply_ite (BitVec.setWidth 8), BitVec.getLsbD_extractLsb']
  rw [eval_pick (y := s.extractLsb' (j / 16 * 128) 128) (.inr ⟨rfl, rfl⟩) fun i hi => by
    have : (((Vec.table (.v a n) 8).drop (j / 16 * 2)).take 2).getD i (.c 0) = (Vec.table (.v a n) 8).getD (j / 16 * 2 + i) (.c 0) := by
      simp only [List.getD, List.getElem?_take, List.getElem?_drop, show i < 2 by omega, if_true]
    rw [this, eval_table (sym := sym) (nx := nx) _ (by omega), h _ (by omega), slice_slice _ (by omega)]; congr 1; omega]
  rw [hc _ b.2.1, ← nat_ext _ _ _ (by omega), slice_slice c (by omega), slice_slice c (by omega), decide_eq_true (by omega), decide_eq_true (by omega), show j / 8 * 64 + (j % 8 * 8 + 7) = j / 16 * 128 + (j % 16 * 8 + 7) by omega,
    show j / 8 * 64 + j % 8 * 8 = j / 16 * 128 + j % 16 * 8 by omega, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
  cases c.getLsbD _ <;> simp [W.ofBool, Vec.zero, eval_c]
theorem shufb_spec (x y : BitVec 128) σ : packed_elem_op .PB_Pshufb x y σ = .ok (pshufb x y) σ := rfl
theorem vexPermq (bs h) (H : vhd bs = some h) (ok : (h.map == 3 && h.pp == 1#2 && h.w && h.op == 0x00#8 && h.l && bs.length == (h.rm bs).fin + 1 && vexOk [] h.map h.op h.pfx (bs.getD h.k 0#8)) = true) :
    Executes bs [] (vI .vpermq [.v (reg4 h.r (regF bs h.k)) h.vl, (h.rm bs).vop h.vl, .imm ((bs.getD (h.rm bs).fin 0#8).setWidth 64)]) := by
  obtain ⟨hv, -, hk⟩ := vhd_lt H
  obtain ⟨r, x, b, w, vl, v, pp, map, op, k⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hl⟩, ok⟩ := ok
  simp only [VH.rm, VH.vl, regF] at *
  generalize hR : rmo x b bs k 1 = R at *
  open_exec
  have hd := reg4_lt r ((bs.getD k 0#8).extractLsb' 3 3)
  rm_cases
  all_goals
    vec_sem [show v < 32 by omega, nb, Vec.permQ, Vec.shuf4, Vec.width, imm8_nat, List.headD_cons] at h1
    subst h1
    open_access
    refine vex_spec H hs code p (.inl (by dsimp only; omega)) F ok ?_
    run_rm []
    post_plain
    plain_write
    rw [slice_permq _ _ hj]; elems [hr]
theorem vexShufd (bs h) (H : vhd bs = some h) (ok : (h.map == 1 && h.pp == 1#2 && h.op == 0x70#8 && h.v == 0 && bs.length == (h.rm bs).fin + 1 && vexOk [] h.map h.op h.pfx (bs.getD h.k 0#8)) = true) :
    Executes bs [] (vI .vpshufd [.v (reg4 h.r (regF bs h.k)) h.vl, (h.rm bs).vop h.vl, .imm ((bs.getD (h.rm bs).fin 0#8).setWidth 64)]) := by
  obtain ⟨hv, -, hk⟩ := vhd_lt H
  obtain ⟨r, x, b, w, vl, v, pp, map, op, k⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, v0⟩, hl⟩, ok⟩ := ok
  simp only [VH.rm, VH.vl, regF] at *
  generalize hR : rmo x b bs k 1 = R at *
  open_exec
  have hd := reg4_lt r ((bs.getD k 0#8).extractLsb' 3 3)
  rm_cases <;> cases vl
  all_goals
    vec_sem [show v < 32 by omega, nb, Vec.shuf4, imm8_nat] at h1
    subst h1
    open_access
    refine vex_spec H hs code p (.inl (by dsimp only; omega)) F ok ?_
    run_rm [v0]
    post_plain
    plain_write
    rw [slice_pshufd _ _ (by decide) hj]; elems [hr]
theorem vexUnpcklwd (bs h) (H : vhd bs = some h) (ok : (h.map == 1 && h.pp == 1#2 && h.op == 0x61#8 && bs.length == (h.rm bs).fin && vexOk [] h.map h.op h.pfx (bs.getD h.k 0#8)) = true) :
    Executes bs [] (vI .vpunpcklwd [.v (reg4 h.r (regF bs h.k)) h.vl, .v h.v h.vl, (h.rm bs).vop h.vl]) := by
  obtain ⟨hv, -, hk⟩ := vhd_lt H
  obtain ⟨r, x, b, w, vl, v, pp, map, op, k⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hl⟩, ok⟩ := ok
  simp only [VH.rm, VH.vl, regF] at *
  generalize hR : rmo x b bs k 1 = R at *
  open_exec
  have hd := reg4_lt r ((bs.getD k 0#8).extractLsb' 3 3)
  rm_cases <;> cases vl
  all_goals
    vec_sem [show v < 32 by omega, nb, Vec.unpack] at h1
    subst h1
    open_access
    refine vex_spec H hs code p (.inl (by dsimp only; omega)) F ok ?_
    run_rm []
    post_plain
    plain_write
    rw [slice_unpack _ _ (by decide) (by decide) hj]
    by_cases c : j % 2 = 0 <;> simp only [c, if_true, if_false, seval, Nat.add_assoc] <;> elems [hr]
theorem vexPermd (bs h) (H : vhd bs = some h) (ok : (h.map == 2 && h.pp == 1#2 && !h.w && h.op == 0x36#8 && h.l && bs.length == (h.rm bs).fin && vexOk [] h.map h.op h.pfx (bs.getD h.k 0#8)) = true) :
    Executes bs [] (vI .vpermd [.v (reg4 h.r (regF bs h.k)) h.vl, .v h.v h.vl, (h.rm bs).vop h.vl]) := by
  obtain ⟨hv, -, hk⟩ := vhd_lt H
  obtain ⟨r, x, b, w, vl, v, pp, map, op, k⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hl⟩, ok⟩ := ok
  simp only [VH.rm, VH.vl, regF] at *
  generalize hR : rmo x b bs k 1 = R at *
  open_exec
  have hd := reg4_lt r ((bs.getD k 0#8).extractLsb' 3 3)
  rm_cases
  all_goals
    vec_sem [show v < 32 by omega, nb, Vec.permV, Vec.noNarrowBcast, Vec.isBcast, Option.any_some, Option.any_none] at h1
    subst h1
    open_access
    refine vex_spec H hs code p (.inl (by dsimp only; omega)) F ok ?_
    run_rm []
    post_plain
    plain_write
    rw [slice_permute _ _ (by decide) hj]; refine permd_ours _ _ hj (fun i hi => ?_) fun i hi => ?_ <;> elems [hr]
theorem vexShufb (bs h) (H : vhd bs = some h) (ok : (h.map == 2 && h.pp == 1#2 && h.op == 0x00#8 && bs.length == (h.rm bs).fin && vexOk [] h.map h.op h.pfx (bs.getD h.k 0#8)) = true) :
    Executes bs [] (vI .vpshufb [.v (reg4 h.r (regF bs h.k)) h.vl, .v h.v h.vl, (h.rm bs).vop h.vl]) := by
  obtain ⟨hv, -, hk⟩ := vhd_lt H
  obtain ⟨r, x, b, w, vl, v, pp, map, op, k⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hl⟩, ok⟩ := ok
  simp only [VH.rm, VH.vl, regF] at *
  generalize hR : rmo x b bs k 1 = R at *
  open_exec
  have hd := reg4_lt r ((bs.getD k 0#8).extractLsb' 3 3)
  rm_cases <;> cases vl
  all_goals
    vec_sem [show v < 32 by omega, nb, Vec.shufb, lane_el] at h1
    subst h1
    open_access
    refine vex_spec H hs code p (.inl (by dsimp only; omega)) F ok ?_
    run_rm [] using [binop_spec .PB_Pshufb 128 _ shufb_spec]
    post_plain
    plain_write
    refine shufb_ours _ _ (by decide) hj (fun i hi => ?_) fun i hi => ?_ <;> elems [hr]
theorem evexPermq (bs h) (H : ehd bs = some h) (ok : (h.map == 3 && h.pp == 1#2 && h.w && h.op == 0x00#8 && h.ll != 0 && bs.length == (h.rm bs h.full).fin + 1 && evexOk [.avx512] h (bs.getD 5 0#8)) = true) :
    Executes bs [.avx512] (vI .vpermq [.v (h.reg bs) h.vl, h.op2 (h.rm bs h.full) h.vl, .imm ((bs.getD (h.rm bs h.full).fin 0#8).setWidth 64)] h.aaa (h.z == 1#1)) := by
  obtain ⟨hv, -, ha8, -⟩ := ehd_lt H
  obtain ⟨r, x, b, rr, z, w, bc, v, ll, aaa, map, pp, op⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', bne_iff_ne] at ok
  obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, l0⟩, hl⟩, ok⟩ := ok
  simp only [EH.rm, EH.reg, regF] at *
  generalize hR : rmo x b bs 5 _ = R at *
  open_exec
  evex_cases
  all_goals try exact absurd rfl l0
  all_goals
    vec_sem [hv, EH.vl, nb, Vec.permQ, Vec.shuf4, Vec.width, imm8_nat, List.headD_cons] at h1
    subst h1
    open_access
    refine evex_spec H hs code p F ok ?_
    run_rm []
    post_plain
    masked_write
    first | rw [slice_permq256 _ _ hj] | rw [slice_permq512 _ _ hj]
    elems [hr]
theorem evexShufd (bs h) (H : ehd bs = some h) (ok : (h.map == 1 && h.pp == 1#2 && !h.w && h.op == 0x70#8 && !h.bc && bs.length == (h.rm bs h.full).fin + 1 && evexOk [.avx512] h (bs.getD 5 0#8)) = true) :
    Executes bs [.avx512] (vI .vpshufd [.v (h.reg bs) h.vl, h.op2 (h.rm bs h.full) h.vl, .imm ((bs.getD (h.rm bs h.full).fin 0#8).setWidth 64)] h.aaa (h.z == 1#1)) := by
  obtain ⟨hv, -, ha8, -⟩ := ehd_lt H
  obtain ⟨r, x, b, rr, z, w, bc, v, ll, aaa, map, pp, op⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', bne_iff_ne] at ok
  obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, b0⟩, hl⟩, ok⟩ := ok
  simp only [EH.rm, EH.reg, regF] at *
  generalize hR : rmo x b bs 5 _ = R at *
  open_exec
  evex_cases
  all_goals try cases b0
  all_goals
    vec_sem [hv, EH.vl, nb, Vec.shuf4, imm8_nat] at h1
    subst h1
    open_access
    refine evex_spec H hs code p F ok ?_
    run_rm []
    post_plain
    masked_write
    rw [slice_pshufd _ _ (by decide) hj]; elems [hr]
theorem evexUnpcklq (bs h) (H : ehd bs = some h) (ok : (h.map == 1 && h.pp == 1#2 && h.w && h.op == 0x6c#8 && bs.length == (h.rm bs h.full).fin && evexOk [.avx512] h (bs.getD 5 0#8)) = true) :
    Executes bs [.avx512] (vI .vpunpcklqdq [.v (h.reg bs) h.vl, .v h.v h.vl, h.op2 (h.rm bs h.full) h.vl] h.aaa (h.z == 1#1)) := by
  obtain ⟨hv, -, ha8, -⟩ := ehd_lt H
  obtain ⟨r, x, b, rr, z, w, bc, v, ll, aaa, map, pp, op⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', bne_iff_ne] at ok
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hl⟩, ok⟩ := ok
  simp only [EH.rm, EH.reg, regF] at *
  generalize hR : rmo x b bs 5 _ = R at *
  open_exec
  evex_cases
  all_goals
    vec_sem [hv, EH.vl, nb, Vec.unpack] at h1
    subst h1
    open_access
    refine evex_spec H hs code p F ok ?_
    run_rm []
    post_plain
    masked_write
    rw [slice_unpack _ _ (by decide) (by decide) hj]
    by_cases c : j % 2 = 0 <;> simp only [c, if_true, if_false, seval, Nat.add_assoc] <;> elems [hr]
theorem evexUnpckhq (bs h) (H : ehd bs = some h) (ok : (h.map == 1 && h.pp == 1#2 && h.w && h.op == 0x6d#8 && bs.length == (h.rm bs h.full).fin && evexOk [.avx512] h (bs.getD 5 0#8)) = true) :
    Executes bs [.avx512] (vI .vpunpckhqdq [.v (h.reg bs) h.vl, .v h.v h.vl, h.op2 (h.rm bs h.full) h.vl] h.aaa (h.z == 1#1)) := by
  obtain ⟨hv, -, ha8, -⟩ := ehd_lt H
  obtain ⟨r, x, b, rr, z, w, bc, v, ll, aaa, map, pp, op⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', bne_iff_ne] at ok
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hl⟩, ok⟩ := ok
  simp only [EH.rm, EH.reg, regF] at *
  generalize hR : rmo x b bs 5 _ = R at *
  open_exec
  evex_cases
  all_goals
    vec_sem [hv, EH.vl, nb, Vec.unpack] at h1
    subst h1
    open_access
    refine evex_spec H hs code p F ok ?_
    run_rm []
    post_plain
    masked_write
    rw [slice_unpack _ _ (by decide) (by decide) hj]
    by_cases c : j % 2 = 0 <;> simp only [c, if_true, if_false, seval, Nat.add_assoc] <;> elems [hr]
theorem evexPermi2q (bs h) (H : ehd bs = some h) (ok : (h.map == 2 && h.pp == 1#2 && h.w && h.op == 0x76#8 && bs.length == (h.rm bs h.full).fin && evexOk [.avx512] h (bs.getD 5 0#8)) = true) :
    Executes bs [.avx512] (vI .vpermi2q [.v (h.reg bs) h.vl, .v h.v h.vl, h.op2 (h.rm bs h.full) h.vl] h.aaa (h.z == 1#1)) := by
  obtain ⟨hv, -, ha8, -⟩ := ehd_lt H
  obtain ⟨r, x, b, rr, z, w, bc, v, ll, aaa, map, pp, op⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', bne_iff_ne] at ok
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hl⟩, ok⟩ := ok
  simp only [EH.rm, EH.reg, regF] at *
  generalize hR : rmo x b bs 5 _ = R at *
  open_exec
  evex_cases
  all_goals
    vec_sem [hv, EH.vl, nb, Vec.perm2, Vec.noNarrowBcast, lane_el, Nat.mul_div_cancel] at h1
    subst h1
    open_access
    refine evex_spec H hs code p F ok ?_
    run_rm [evex_elem]
    post_plain
    masked_write
    refine perm2_done hj (by decide) (by decide) (by decide) ?_ (fun i hi => ?_) (fun i hi => ?_) <;> elems [hr]
theorem evexPermt2q (bs h) (H : ehd bs = some h) (ok : (h.map == 2 && h.pp == 1#2 && h.w && h.op == 0x7e#8 && bs.length == (h.rm bs h.full).fin && evexOk [.avx512] h (bs.getD 5 0#8)) = true) :
    Executes bs [.avx512] (vI .vpermt2q [.v (h.reg bs) h.vl, .v h.v h.vl, h.op2 (h.rm bs h.full) h.vl] h.aaa (h.z == 1#1)) := by
  obtain ⟨hv, -, ha8, -⟩ := ehd_lt H
  obtain ⟨r, x, b, rr, z, w, bc, v, ll, aaa, map, pp, op⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', bne_iff_ne] at ok
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hl⟩, ok⟩ := ok
  simp only [EH.rm, EH.reg, regF] at *
  generalize hR : rmo x b bs 5 _ = R at *
  open_exec
  evex_cases
  all_goals
    vec_sem [hv, EH.vl, nb, Vec.perm2, Vec.noNarrowBcast, lane_el, Nat.mul_div_cancel] at h1
    subst h1
    open_access
    refine evex_spec H hs code p F ok ?_
    run_rm [evex_elem]
    post_plain
    masked_write
    refine perm2_done hj (by decide) (by decide) (by decide) ?_ (fun i hi => ?_) (fun i hi => ?_) <;> elems [hr]
theorem evexShufb (bs h) (H : ehd bs = some h) (ok : (h.map == 2 && h.pp == 1#2 && !h.w && h.op == 0x00#8 && !h.bc && bs.length == (h.rm bs h.full).fin && evexOk [.avx512] h (bs.getD 5 0#8)) = true) :
    Executes bs [.avx512] (vI .vpshufb [.v (h.reg bs) h.vl, .v h.v h.vl, h.op2 (h.rm bs h.full) h.vl] h.aaa (h.z == 1#1)) := by
  obtain ⟨hv, -, ha8, -⟩ := ehd_lt H
  obtain ⟨r, x, b, rr, z, w, bc, v, ll, aaa, map, pp, op⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', bne_iff_ne] at ok
  obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, b0⟩, hl⟩, ok⟩ := ok
  simp only [EH.rm, EH.reg, regF] at *
  generalize hR : rmo x b bs 5 _ = R at *
  open_exec
  evex_cases
  all_goals try cases b0
  all_goals
    vec_sem [hv, EH.vl, nb, Vec.shufb, lane_el] at h1
    subst h1
    open_access
    refine evex_spec H hs code p F ok ?_
    run_rm [] using [binop_spec .PB_Pshufb 128 _ shufb_spec]
    post_plain
    first | masked_write | (rw [← BitVec.setWidth_eq (kmask _ aaa)]; masked_write)
    refine shufb_ours _ _ (by decide) hj (fun i hi => ?_) fun i hi => ?_ <;> elems [hr]

end SailX86
