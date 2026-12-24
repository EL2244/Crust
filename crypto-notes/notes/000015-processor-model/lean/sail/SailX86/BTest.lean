import SailX86.BMask
/-! # From vectors to flags and mask registers -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
theorem orAll_bit (l : List E) (i : Nat) : ((Vec.orAll l).eval sym nx reg ld).getLsbD i = l.any fun e => (e.eval sym nx reg ld).getLsbD i := by
  induction l with
  | nil => simp [Vec.orAll, Vec.zero, ours]
  | cons x r ih => cases r with
    | nil => simp [Vec.orAll]
    | cons y r => rw [Vec.orAll, eval_or, BitVec.getLsbD_or, ih]; rfl; nofun
theorem bits_bit (n : Nat) (h : n ≤ 64) (f : Nat → E) (i : Nat) : ((Vec.bits n f).eval sym nx reg ld).getLsbD i = (decide (i < n) && ((f i).eval sym nx reg ld).getLsbD 0) := by
  rw [Vec.bits, orAll_bit, List.any_map, Bool.eq_iff_iff]
  simp only [List.any_eq_true, List.mem_range, Function.comp, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨j, a, b⟩
    rw [eval_shl (by omega), eval_ext] at b
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at b
    obtain rfl : i = j := by omega
    exact ⟨a, by simpa using b.2.2.2⟩
  · rintro ⟨a, b⟩
    refine ⟨i, a, ?_⟩
    rw [eval_shl (by omega), eval_ext]; simp [show i < 64 by omega]; simpa using b
theorem fold_bit (g : Nat → BitVec 1) (n : Nat) (h : n ≤ 64) (i : Nat) :
    ((List.range n).foldl (fun (r : W) (j : Nat) => BitVec.update r ((0 : Int) + j).toNat (g j)) 0#64).getLsbD i = (decide (i < n) && (g i).getLsbD 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, show ((0 : Int) + n).toNat = n by omega]
    show (BitVec.updateSubrange' _ n 1 (g n)).getLsbD i = _
    rw [getLsbD_update, ih (by omega)]
    by_cases e : i = n
    · simp [e, show n < 64 by omega]
    · rw [if_neg (by omega)]; congr 1; apply decide_eq_decide.2; omega
theorem bits_eq {n : Nat} {f : Nat → E} {g : Nat → BitVec 1} (h : n ≤ 64) (e : ∀ j < n, ((f j).eval sym nx reg ld).getLsbD 0 = (g j).getLsbD 0) :
    (Vec.bits n f).eval sym nx reg ld = (List.range n).foldl (fun (r : W) (j : Nat) => BitVec.update r ((0 : Int) + j).toNat (g j)) 0#64 := by
  ext i hi; simp only [← BitVec.getLsbD_eq_getElem, bits_bit n h, fold_bit g n h]
  by_cases c : i < n <;> simp only [c, decide_true, decide_false, Bool.false_and, Bool.true_and]; exact e i c
def bitsOf (n : Nat) (g : Nat → BitVec 1) : W := (List.range n).foldl (fun (r : W) (j : Nat) => BitVec.update r ((0 : Int) + j).toNat (g j)) 0#64
theorem ptestm_eq (a b : BitVec n) (ng) : avx_ptestm 64 a b ng = bitsOf (n / 64) fun j => ~~~zb (a.extractLsb' (j * 64) 64 &&& b.extractLsb' (j * 64) 64) ^^^ ng := by
  unfold avx_ptestm
  simp only [Id.run, bind_pure_comp, map_pure, bind_pure, pure_bind]
  refine (id_range ..).trans ?_
  rw [show (Int.tdiv (Sail.BitVec.length b) (64 : Nat) - 1 + 1 - 0).toNat = n / 64 from count_nat _]
  refine fold_congr _ _ fun r j _ => ?_
  rw [b_nonzero _ (by decide), velem_eq _ (by decide), velem_eq _ (by decide), show ((0 : Int) + j).toNat = j by omega]
theorem pcmp_eq (a b : BitVec n) : avx_pcmp_u 64 a b 1 = bitsOf (n / 64) fun j => is_gt_u (b.extractLsb' (j * 64) 64) (a.extractLsb' (j * 64) 64) := by
  unfold avx_pcmp_u
  simp only [Id.run, bind_pure_comp, map_pure, bind_pure, pure_bind]
  refine (id_range ..).trans ?_
  rw [show (Int.tdiv (Sail.BitVec.length b) (64 : Nat) - 1 + 1 - 0).toNat = n / 64 from count_nat _]
  refine fold_congr _ _ fun r j _ => ?_
  rw [velem_eq _ (by decide), velem_eq _ (by decide), show ((0 : Int) + j).toNat = j by omega]; rfl
theorem mov2m_eq (a : BitVec n) : avx_vpmov2m 64 a = bitsOf (n / 64) fun j => a.extractLsb' (j * 64 + 63) 1 := by
  unfold avx_vpmov2m
  simp only [Id.run, bind_pure_comp, map_pure, bind_pure, pure_bind]
  refine (id_range ..).trans ?_
  rw [show (Int.tdiv (Sail.BitVec.length a) (64 : Nat) - 1 + 1 - 0).toNat = n / 64 from count_nat _]
  refine fold_congr _ _ fun r j _ => ?_
  rw [access_eq, show (((0 : Int) + j + 1) * (64 : Nat) - 1).toNat = j * 64 + 63 by omega]
theorem gt_bit (a b : W) : (is_gt_u b a).getLsbD 0 = (Op.eval .ltu a b c).getLsbD 0 := by
  have := a.isLt; have := b.isLt
  have e : is_gt_u b a = (a.setWidth 65 - b.setWidth 65).extractLsb' 64 1 := by simp only [is_gt_u, access_eq, Sail.BitVec.length, sail_simp, seval]
  rw [e, bit_ite, BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_setWidth]; simp only [Op.eval, W.ofBool]
  split <;> split <;> first | rfl | (exfalso; simp [BitVec.lt_def, BitVec.ult] at *; omega)
theorem and_kmask (R : Regs reg σ) (ha : a < 8) (x : W) : (if a = 0 then x else x &&& reg (Loc.k a)) = x &&& kmask σ a := by
  unfold kmask; split
  · exact BitVec.and_allOnes.symm
  · rw [R.k _ ha]
attribute [local sail_simp] evex_kreg_dest evex_elem
set_option hygiene false in
macro "evex_open" : tactic => `(tactic| (
  obtain ⟨hv, -, ha8, -⟩ := ehd_lt H
  obtain ⟨r, x, b, rr, z, w, bc, v, ll, aaa, map, pp, op⟩ := h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at ok))
set_option hygiene false in
macro "to_k" : tactic => `(tactic| (
    post_plain
    simp only [kmask_set, set_Z]
    refine Regs.setK (by sail_inv) hd ((and_kmask hr ha8 _).trans (congrArg (· &&& _) (bits_eq (by decide) fun j hj => ?_)))))
theorem testm (bs h) (H : ehd bs = some h) (ok : (h.map == 2 && (h.pp == 1#2 || h.pp == 2#2) && h.w && h.z == 0#1 && h.op == 0x27#8 && bs.length == (h.rm bs h.full).fin && evexOk [.avx512] h (bs.getD 5 0#8)) = true) :
    Executes bs [.avx512] (vI (if h.pp = 1#2 then .vptestmq else .vptestnmq) [.k (regF bs 5).toNat, .v h.v h.vl, h.op2 (h.rm bs h.full) h.vl] h.aaa) := by
  evex_open
  obtain ⟨⟨⟨⟨⟨⟨rfl, o⟩, rfl⟩, rfl⟩, rfl⟩, hl⟩, ok⟩ := ok
  simp only [EH.rm, regF] at *
  generalize hR : rmo x b bs 5 _ = R at *
  open_exec
  have hd := ((bs.getD 5 0#8).extractLsb' 3 3).isLt
  rcases o with rfl | rfl <;> evex_cases
  all_goals
    simp only [seval, if_true, if_false] at h1
    vec_sem [hv, EH.vl, nb, Vec.testm, Vec.toK, List.tail_cons] at h1
    subst h1
    open_access
    refine evex_spec H hs code p F ok ?_
    run_rm [ptestm_eq]
    to_k
    try simp only [Vec.flip]
    elems [hr]
    rw [b_eqz]; generalize zb _ = y; revert y; decide
theorem cmpltu (bs h) (H : ehd bs = some h) (ok : (h.map == 3 && h.pp == 1#2 && h.w && h.z == 0#1 && h.op == 0x1e#8 && bs.getD (h.rm bs h.full).fin 0#8 == 1#8 && bs.length == (h.rm bs h.full).fin + 1 &&
      evexOk [.avx512] h (bs.getD 5 0#8)) = true) :
    Executes bs [.avx512] (vI .vpcmpuq [.k (regF bs 5).toNat, .v h.v h.vl, h.op2 (h.rm bs h.full) h.vl, .imm 1] h.aaa) := by
  evex_open
  obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, im⟩, hl⟩, ok⟩ := ok
  simp only [EH.rm, regF] at *
  generalize hR : rmo x b bs 5 _ = R at *
  open_exec
  have hd := ((bs.getD 5 0#8).extractLsb' 3 3).isLt
  evex_cases
  all_goals
    simp only [seval] at im
    vec_sem [hv, EH.vl, nb, Vec.cmpI, Vec.toK, Vec.lt, List.tail_cons] at h1
    subst h1
    open_access
    refine evex_spec H hs code p F ok ?_
    run_rm [im, pcmp_eq]
    to_k
    elems [hr]
    exact (gt_bit ..).symm
theorem movq2m (bs h) (H : ehd bs = some h) (ok : (h.map == 2 && h.pp == 2#2 && h.w && h.op == 0x39#8 && (h.rm bs 1).isReg && bs.length == 6 && evexOk [.avx512] h (bs.getD 5 0#8)) = true) :
    Executes bs [.avx512] (vI .vpmovq2m [.k (regF bs 5).toNat, h.op2 (h.rm bs 1) h.vl]) := by
  evex_open
  obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rg⟩, hl⟩, ok⟩ := ok
  simp only [EH.rm, regF] at *
  generalize hR : rmo x b bs 5 _ = R at *
  reg_rm
  open_exec
  have hd := ((bs.getD 5 0#8).extractLsb' 3 3).isLt
  rcases evex_ll ok with rfl | rfl | rfl
  all_goals
    vec_sem [EH.vl, Vec.signBits] at h1
    subst h1
    open_access
    refine evex_spec H hs code p F ok ?_
    sail_run [p, hc.long, md, mov2m_eq, xrm_reg]
    post_plain
    simp only [set_Z]
    refine Regs.setK (by sail_inv) hd (bits_eq (by decide) fun j hj => ?_)
    elems [hr]
    simp [show j * 64 + 63 < 512 by omega]
theorem zb_or (x : W) (y : BitVec n) (h : ∀ i, x.getLsbD i = true → ∃ j, y.getLsbD j = true) (h' : ∀ j, y.getLsbD j = true → ∃ i, x.getLsbD i = true) : zb x = zb y := by
  unfold zb; congr 1; apply propext
  constructor <;> intro e <;> ext i hi <;> rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_zero, ← Bool.not_eq_true] <;> intro c
  · obtain ⟨j, d⟩ := h' i c; simp [e] at d
  · obtain ⟨j, d⟩ := h i c; simp [e] at d
theorem ptest_eq {n : Nat} {f : Nat → E} {y : BitVec n} (hn : n % 64 = 0) (h : ∀ l < n / 64, (f l).eval sym nx reg ld = y.extractLsb' (l * 64) 64) :
    Op.eval .eqz ((Vec.orAll ((List.range (n / 64)).map f)).eval sym nx reg ld &&& BitVec.allOnes 64) 0 0 = (zb y).setWidth 64 := by
  rw [b_eqz, BitVec.and_allOnes]; congr 1
  refine zb_or _ _ (fun i c => ?_) fun j c => ?_ <;> simp only [orAll_bit, List.any_map, List.any_eq_true, List.mem_range, Function.comp] at *
  · obtain ⟨l, a, c⟩ := c; rw [h l a] at c; simp only [BitVec.getLsbD_extractLsb', Bool.and_eq_true] at c; exact ⟨_, c.2⟩
  · have := BitVec.lt_of_getLsbD c
    exact ⟨j % 64, j / 64, by omega, by rw [h _ (by omega), BitVec.getLsbD_extractLsb', show j / 64 * 64 + j % 64 = j by omega, c]; simp; omega⟩
theorem lane_el : Vec.lane o 64 l = Vec.el o 64 l := rfl
theorem ptest (bs h) (H : vhd bs = some h) (ok : (h.map == 2 && h.pp == 1#2 && h.op == 0x17#8 && h.v == 0 && bs.length == (h.rm bs).fin && vexOk [] h.map h.op h.pfx (bs.getD h.k 0#8)) = true) :
    Executes bs [] (vI .vptest [.v (reg4 h.r (regF bs h.k)) h.vl, (h.rm bs).vop h.vl]) := by
  vex_open
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hl⟩, ok⟩ := ok
  simp only [VH.rm, VH.vl, regF] at *
  generalize hR : rmo x b bs k 1 = R at *
  open_exec
  rm_cases <;> cases vl
  all_goals
    rw [sem_vI] at h1; dsimp only [semRedV] at h1
    simp only [vI, Vec.test, Vec.un, Vec.same, Vec.load, Vec.memOf, Rm.vop, List.all_cons, List.all_nil, reg4_lt32, nb, List.headD_cons, Option.map_some, Option.map_none, Option.some.injEq, Bool.false_eq_true,
      if_true, if_false, false_and, decide_true, beq_self_eq_true, Bool.and_true, Bool.or_true, Bool.true_or, Nat.reduceBEq, Bool.false_or, show 128 / 8 = 16 from rfl, show 256 / 8 = 32 from rfl, Vec.zero] at h1
    subst h1
    open_access
    refine vex_spec H hs code p (.inl (by dsimp only; omega)) F ok ?_
    run_rm []
    post_plain
    regs_vals
    iterate 2
      refine ptest_eq (by decide) fun l hl => ?_; simp only [lane_el, Vec.andn]; elems [hr]
      ext i hi; simp [← BitVec.getLsbD_eq_getElem, hi, show l * 64 + i < 256 by omega]; try simp [show l * 64 + i < 128 by omega]
    all_goals rfl

end SailX86
