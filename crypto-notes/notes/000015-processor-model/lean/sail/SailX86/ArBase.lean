import SailX86.Vec
/-! # Vector arithmetic: values of elements, and the frames of the proofs -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000
theorem ar_ext {x y : BitVec n} {k : Nat} (k0 : 0 < k) (d : n % k = 0) (h : ∀ j < n / k, x.extractLsb' (j * k) k = y.extractLsb' (j * k) k) : x = y := by
  ext i hi
  have l : i / k < n / k := by
    obtain ⟨c, rfl⟩ := Nat.dvd_of_mod_eq_zero d
    rw [Nat.mul_div_cancel_left _ k0]; exact Nat.div_lt_of_lt_mul hi
  have := congrArg (·.getLsbD (i % k)) (h (i / k) l)
  simpa [← BitVec.getLsbD_eq_getElem, Nat.mod_lt _ k0, Nat.div_add_mod'] using this
theorem ar_lanes {x : BitVec n} {k : Nat} {g : Nat → BitVec k} (k0 : 0 < k) (d : n % k = 0) (h : ∀ j, g j = x.extractLsb' (j * k) k) : lanes n k g = x := ar_ext k0 d fun j hj => by rw [slice_lanes hj, h]
theorem ar_slice_and (x y : BitVec n) : (x &&& y).extractLsb' lo k = x.extractLsb' lo k &&& y.extractLsb' lo k := by ext; simp
theorem ar_slice_or (x y : BitVec n) : (x ||| y).extractLsb' lo k = x.extractLsb' lo k ||| y.extractLsb' lo k := by ext; simp
theorem ar_slice_xor (x y : BitVec n) : (x ^^^ y).extractLsb' lo k = x.extractLsb' lo k ^^^ y.extractLsb' lo k := by ext; simp
theorem ar_and (k n : Nat) (a b : BitVec n) (σ) (k0 : 0 < k) (d : n % k = 0) : packed_binop .PB_And k a b σ = .ok (a &&& b) σ := by
  rw [binop_spec .PB_And k (· &&& ·) (fun _ _ _ => rfl) n a b σ k0, ar_lanes k0 d fun _ => (ar_slice_and ..).symm]
theorem ar_or (k n : Nat) (a b : BitVec n) (σ) (k0 : 0 < k) (d : n % k = 0) : packed_binop .PB_Or k a b σ = .ok (a ||| b) σ := by
  rw [binop_spec .PB_Or k (· ||| ·) (fun _ _ _ => rfl) n a b σ k0, ar_lanes k0 d fun _ => (ar_slice_or ..).symm]
theorem ar_xor (k n : Nat) (a b : BitVec n) (σ) (k0 : 0 < k) (d : n % k = 0) : packed_binop .PB_Xor k a b σ = .ok (a ^^^ b) σ := by
  rw [binop_spec .PB_Xor k (· ^^^ ·) (fun _ _ _ => rfl) n a b σ k0, ar_lanes k0 d fun _ => (ar_slice_xor ..).symm]
theorem ar_unmasked {n nm : Nat} {x o : BitVec n} (k : Nat) (e : nm * k = n) (k0 : 0 < k) (n0 : 0 < nm) (l : nm ≤ 64) : apply_writemask (⟨(kmask σ 0).setWidth nm, z⟩ : Writemask nm) x o = x := by
  rw [mask_eq' e k0 n0]
  refine ar_ext k0 (by rw [← e]; exact Nat.mul_mod_left ..) fun j hj => ?_
  have : j < nm := by rwa [← e, Nat.mul_div_cancel _ k0] at hj
  rw [slice_lanes hj, if_pos]; simp [kmask, this, show j < 64 by omega, -BitVec.reduceAllOnes]
theorem ar_add (x y : BitVec k) (h : k ≤ 64) : (x.setWidth 64 + y.setWidth 64).setWidth k = x + y := by rw [BitVec.setWidth_add _ _ h]; simp [h]
theorem ar_sub (x y : BitVec k) (h : k ≤ 64) : (x.setWidth 64 - y.setWidth 64).setWidth k = x - y := by
  have e (a b : W) : (a + b).setWidth k = a.setWidth k + b.setWidth k := BitVec.setWidth_add _ _ h
  have w : (y.setWidth 64).setWidth k = y := by simp [h]
  rw [BitVec.eq_sub_iff_add_eq]; conv => lhs; rhs; rw [← w]
  rw [← e, BitVec.sub_add_cancel]; simp [h]
theorem ar_or_step {x y : BitVec 512} {k : Nat} (h : ∀ i, y.getLsbD i = true ↔ ∃ j < k, x.getLsbD (i + j) = true) (i : Nat) : (y ||| y >>> k).getLsbD i = true ↔ ∃ j < k + k, x.getLsbD (i + j) = true := by
  rw [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, Bool.or_eq_true, h, h]
  constructor
  · rintro (⟨j, a, b⟩ | ⟨j, a, b⟩)
    · exact ⟨j, by omega, b⟩
    · exact ⟨k + j, by omega, by rwa [show i + (k + j) = k + i + j by omega]⟩
  · rintro ⟨j, a, b⟩
    by_cases c : j < k
    · exact .inl ⟨j, c, b⟩
    · exact .inr ⟨j - k, by omega, by rwa [show k + i + (j - k) = i + j by omega]⟩
theorem ar_nonzero (v : BitVec n) (h : n ≤ 512) : is_nonzero v = if v = 0#n then 0#1 else 1#1 := by
  have s0 : ∀ i, (v.setWidth 512).getLsbD i = true ↔ ∃ j < 1, (v.setWidth 512).getLsbD (i + j) = true := fun i => by simp
  have s := ar_or_step (ar_or_step (ar_or_step (ar_or_step (ar_or_step (ar_or_step (ar_or_step (ar_or_step (ar_or_step s0)))))))) 0
  have e : (is_nonzero v).getLsbD 0 = true ↔ ∃ j < 512, (v.setWidth 512).getLsbD (0 + j) = true := by
    rw [← s]; simp only [is_nonzero, or_reduce, access_eq, BitVec.getLsbD_extractLsb', zero_extend, Sail.BitVec.zeroExtend, Sail.shiftr]; simp
  split
  · subst v; rcases bv1 (is_nonzero 0#n) with a | a <;> simp_all
  · rename_i c
    rcases bv1 (is_nonzero v) with a | a
    · refine absurd ?_ c; ext i hi
      rw [a] at e; simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_zero] at *
      cases g : v.getLsbD i; · rfl
      exact absurd (e.2 ⟨i, by omega, by simp [g]; omega⟩) (by simp)
    · exact a

def vexOkBin (map : Nat) (op : Byte) (bs : List Byte) (h : VH) : Bool :=
  h.map == map && h.pp == 1#2 && h.op == op && bs.length == (h.rm bs).fin && vexOk [] h.map h.op h.pfx (bs.getD h.k 0#8)
def evexOkBin (fs : List Need) (map : Nat) (w : Bool) (op : Byte) (bs : List Byte) (h : EH) : Bool :=
  h.map == map && h.pp == 1#2 && h.w == w && h.op == op && bs.length == (h.rm bs h.full).fin && evexOk fs h (bs.getD 5 0#8)
set_option hygiene false in
/-- d, v, r/m by VEX: the equations of the elements are left -/
macro "vex_bin " u:term : tactic => `(tactic| (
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
    vec_sem [show v < 32 by omega, nb, Vec.cmp] at h1
    subst h1
    open_access
    refine vex_spec H hs code p (.inl (by dsimp only; omega)) F ok ?_
    run_rm [] using [$u]
    post_plain
    plain_write
    try rw [slice_lanes hj]))
set_option hygiene false in
macro "evex_bin " u:term : tactic => `(tactic| (
  obtain ⟨hv, -, ha8, -⟩ := ehd_lt H
  obtain ⟨r, x, b, rr, z, w, bc, v, ll, aaa, map, pp, op⟩ := h
  simp only [evexOkBin, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hl⟩, ok⟩ := ok
  simp only [evexOps, EH.rm, EH.reg, regF] at *
  generalize hR : rmo x b bs 5 _ = R at *
  open_exec
  evex_cases
  all_goals
    vec_sem [hv, EH.vl, nb, Vec.madd52, reg5_lt] at h1
    subst h1
    open_access
    refine evex_spec H hs code p F ok ?_
    run_rm [evex_elem] using [$u]
    post_plain
    masked_write
    try rw [slice_lanes hj]))
set_option hygiene false in
/-- the element equation, also where both sources are one register -/
macro "bin_elems" " [" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  try simp only [Operand.v.injEq, and_true, reduceCtorEq, if_false]
  try simp only [ar_slice_and, ar_slice_or, ar_slice_xor, Vec.zero, Vec.ones, Vec.mask, Vec.eq, Vec.lt, if_true, eval_ite]
  try elems [hr]
  all_goals first | (split <;> (try subst_vars) <;> simp (disch := omega) only [BitVec.sub_self, BitVec.xor_self, BitVec.setWidth_zero, BitVec.ofNat_eq_ofNat, $ls,*]; done) | simp (disch := omega) only [$ls,*]))

end SailX86
