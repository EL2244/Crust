import SailX86.ArShift
import SailX86.PBase
/-! # Values of elements: products, minima, maxima, saturation -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

/-- our value on two elements -/
def onEl (k : Nat) (f : E → E → E) (x y : BitVec k) : BitVec k := ((f (.c (x.setWidth 64)) (.c (y.setWidth 64))).eval (fun _ => 0) 0 (fun _ => 0) fun _ => 0).setWidth k
theorem pr_slice (i : Int) (lo len n : Nat) (h : lo + len ≤ n) : get_slice_int len i lo = (BitVec.ofInt n i).extractLsb' lo len := by
  ext j hj; simp only [get_slice_int, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and]; exact getLsbD_ofInt _ (by omega) (by omega)
theorem pr_slice0 (i : Int) (n : Nat) : get_slice_int n i 0 = BitVec.ofInt n i := by rw [pr_slice i 0 n n (by omega), slice_whole]
theorem pr_gt (x y : BitVec k) : is_gt_u x y = if y.toNat < x.toNat then 1#1 else 0#1 := by
  have := x.isLt; have := y.isLt
  refine (access_eq ..).trans ?_
  show (y.setWidth (k + 1) - x.setWidth (k + 1)).extractLsb' k 1 = _
  rw [bit_ite, BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.pow_succ, Nat.mod_eq_of_lt (a := x.toNat) (by omega), Nat.mod_eq_of_lt (a := y.toNat) (by omega)]
  generalize 2 ^ k = p at *
  by_cases c : y.toNat < x.toNat
  · rw [if_pos c, Nat.mod_eq_of_lt (a := p * 2 - _ + _) (by omega), Nat.div_eq_of_lt_le (k := 1) (by omega) (by omega)]; rfl
  · rw [if_neg c, show p * 2 - x.toNat + y.toNat = y.toNat - x.toNat + p * 2 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (a := y.toNat - _) (by omega), Nat.div_eq_of_lt (by omega)]; rfl
theorem pr_blend (a b : BitVec n) (c : Prop) [Decidable c] : blend a b (if c then 1#1 else 0#1) = if c then b else a := by
  split
  · exact blend_bool a b true
  · exact blend_bool a b false
theorem pr_wide (x : BitVec k) (h : k ≤ 64) : (x.setWidth 64).toNat = x.toNat := by rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) h))]
theorem pr_min (h : k ≤ 64) (x y : BitVec k) : min_u x y = onEl k (fun a b => .mux (.op2 .ltu a b) a b) x y := by
  simp only [min_u, pr_gt, pr_blend, onEl, ours, Op.eval, pr_wide _ h, W.ofBool]
  by_cases a : x.toNat < y.toNat <;> by_cases b : y.toNat < x.toNat <;> simp [a, b, h] <;> first | omega | exact BitVec.eq_of_toNat_eq (by omega)
theorem pr_max (h : k ≤ 64) (x y : BitVec k) : max_u x y = onEl k (fun a b => .mux (.op2 .ltu a b) b a) x y := by
  simp only [max_u, pr_gt, pr_blend, onEl, ours, Op.eval, pr_wide _ h, W.ofBool]
  by_cases a : x.toNat < y.toNat <;> simp [a, h]
theorem pr_subus (x y : BitVec 8) : sat_sub_u x y = onEl 8 (fun a b => .mux (.op2 .ltu a b) Vec.zero (a.sub b)) x y := by
  have g := pr_gt y x
  show ((x.setWidth 9 - y.setWidth 9).extractLsb' 0 8 &&& (~~~(is_gt_u y x)).signExtend 8) = _
  simp only [g, onEl, ours, Op.eval, pr_wide _ (show 8 ≤ 64 by omega), W.ofBool, Vec.zero]
  by_cases a : x.toNat < y.toNat <;> simp only [a, if_true, if_false, decide_true, decide_false, Bool.false_eq_true]
  · rw [if_neg (by decide)]; exact BitVec.and_zero
  · rw [show (~~~0#1).signExtend 8 = BitVec.allOnes 8 from rfl, BitVec.and_allOnes]
    have := x.isLt; have := y.isLt
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
theorem pr_mullo (h : k ≤ 64) (x y : BitVec k) : to_bits_truncate (l := k) (x.toInt * y.toInt) = onEl k (.op2 .mul) x y := by
  simp only [to_bits_truncate, pr_slice0, BitVec.ofInt_mul, BitVec.ofInt_toInt, onEl, ours, Op.eval]
  rw [BitVec.setWidth_mul _ _ h]; simp [h]
theorem pr_sx (x : BitVec k) : x.signExtend 64 = BitVec.ofInt 64 x.toInt := rfl
theorem pr_zx (x : BitVec k) : x.setWidth 64 = BitVec.ofInt 64 x.toNat := by rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat]
macro "pr_open" : tactic => `(tactic| simp (disch := omega) only [onEl, Vec.smul, Vec.usmul, Vec.dot, Vec.satS, ours, Op.eval, slice_wide, BitVec.setWidth_eq, BitVec.setWidth_setWidth_of_le])
theorem pr_mulhs (x y : BitVec 16) : get_slice_int 16 (x.toInt * y.toInt) 16 = onEl 16 (fun a b => (Vec.smul 16 a b).ext 16 16) x y := by
  pr_open; rw [pr_slice _ _ _ 64 (by omega), pr_sx, pr_sx, BitVec.ofInt_mul]
theorem pr_mulhu (x y : BitVec 16) : get_slice_int 16 (x.toNat * y.toNat) 16 = onEl 16 (fun a b => (E.op2 .mul a b).ext 16 16) x y := by
  pr_open; rw [pr_slice _ _ _ 64 (by omega), pr_zx x, pr_zx y, BitVec.ofInt_mul]
theorem pr_bound {a b : Int} {A B : Nat} (ha : a.natAbs ≤ A) (hb : b.natAbs ≤ B) : (a * b).natAbs ≤ A * B := Int.natAbs_mul .. ▸ Nat.mul_le_mul ha hb
theorem pr_abs16 (x : BitVec 16) : x.toInt.natAbs ≤ 32768 := by have := x.isLt; rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
theorem pr_abs8 (x : BitVec 8) : x.toInt.natAbs ≤ 128 := by have := x.isLt; rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
theorem pr_mulhrs (x y : BitVec 16) : mulhrs x y = onEl 16 (fun a b => ((Vec.smul 16 a b).add (.c 0x4000)).ext 15 16) x y := by
  pr_open
  have b := pr_bound (pr_abs16 x) (pr_abs16 y)
  rw [pr_sx, pr_sx, ← BitVec.ofInt_mul, show (0x4000 : W) = BitVec.ofInt 64 16384 from rfl, ← BitVec.ofInt_add]
  show (zopz0zKzKzK (get_slice_int 32 ((zopz0zKzKzK (get_slice_int 32 (x.toInt * y.toInt) 0) 14).toInt + 1) 0) 1).extractLsb' 0 16 = _
  rw [ar_sra _ _ (by omega), ar_sra _ _ (by omega)]
  show (BitVec.ofInt 32 ((get_slice_int 32 ((BitVec.ofInt 32 ((get_slice_int 32 (x.toInt * y.toInt) 0).toInt >>> 14)).toInt + 1) 0).toInt >>> 1)).extractLsb' 0 16 = _
  generalize x.toInt * y.toInt = P at *
  have t (i : Int) (h : i.natAbs ≤ 2 ^ 30) : (BitVec.ofInt 32 i).toInt = i := by rw [BitVec.toInt_ofInt, Int.bmod_def]; split <;> omega
  simp only [Int.shiftRight_eq_div_pow]
  rw [pr_slice0, pr_slice0, t P (by omega), t (P / _) (by omega), t _ (by omega)]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofInt, Nat.shiftRight_eq_div_pow]; omega
/-- a sum of two products of halves, as Vec.dot has it on elements -/
def dot2 (s : Nat) (f : E → E → E) (a b : E) : E := (f (a.ext 0 s) (b.ext 0 s)).add (f (a.ext s s) (b.ext s s))
theorem pr_maddwd (x y : BitVec 32) : pmaddwd_pair (x.extractLsb' 0 16) (y.extractLsb' 0 16) (x.extractLsb' 16 16) (y.extractLsb' 16 16) = onEl 32 (dot2 16 (Vec.smul 16)) x y := by
  unfold onEl dot2; pr_open
  rw [pr_sx, pr_sx, pr_sx, pr_sx, ← BitVec.ofInt_mul, ← BitVec.ofInt_mul, ← BitVec.ofInt_add, setWidth_ofInt _ (show 32 ≤ 64 by omega)]; exact pr_slice0 ..
theorem pr_sat (S : Int) (b : S.natAbs ≤ 65280) :
    (((((BitVec.ofInt 17 S).extractLsb' 16 1).signExtend 16 ^^^ 0x7FFF#16) &&& ((BitVec.ofInt 17 S).extractLsb' 16 1 ^^^ (BitVec.ofInt 17 S).extractLsb' 15 1).signExtend 16) |||
      ((BitVec.ofInt 17 S).extractLsb' 0 16 &&& ~~~((BitVec.ofInt 17 S).extractLsb' 16 1 ^^^ (BitVec.ofInt 17 S).extractLsb' 15 1).signExtend 16)) =
    (if S < -32768 then BitVec.ofInt 64 (-32768) else if 32767 < S then 32767#64 else BitVec.ofInt 64 S).setWidth 16 := by
  rw [bit_ite, bit_ite, BitVec.toNat_ofInt]
  have e : (BitVec.ofInt 17 S).extractLsb' 0 16 = (BitVec.ofInt 64 S).setWidth 16 := by rw [slice_zero, setWidth_ofInt _ (by omega), setWidth_ofInt _ (by omega)]
  rw [e]; generalize BitVec.ofInt 64 S = z
  split <;> split <;> split <;> (try split) <;> first | omega | (simp only [BitVec.xor_self, show 1#1 ^^^ 0#1 = 1#1 from rfl, show 0#1 ^^^ 1#1 = 1#1 from rfl, ar_sext1, BitVec.and_zero, BitVec.not_zero,
    BitVec.and_allOnes, BitVec.zero_or, BitVec.not_allOnes, BitVec.or_zero]; try rfl)
theorem pr_maddubs (x y : BitVec 16) : pmaddubsw_pair (x.extractLsb' 0 8) (y.extractLsb' 0 8) (x.extractLsb' 8 8) (y.extractLsb' 8 8) = onEl 16 (fun a b => Vec.satS 16 (dot2 8 Vec.usmul a b)) x y := by
  simp only [dot2]; pr_open
  generalize x.extractLsb' 0 8 = a; generalize y.extractLsb' 0 8 = b; generalize x.extractLsb' 8 8 = c; generalize y.extractLsb' 8 8 = d
  have b1 := pr_bound (a := a.toNat) (A := 255) (by have := a.isLt; omega) (pr_abs8 b)
  have b2 := pr_bound (a := c.toNat) (A := 255) (by have := c.isLt; omega) (pr_abs8 d)
  rw [pr_zx a, pr_zx c, pr_sx, pr_sx, ← BitVec.ofInt_mul, ← BitVec.ofInt_mul, ← BitVec.ofInt_add]
  have u : pmaddubsw_pair a b c d = _ := (by simp only [pmaddubsw_pair, pr_slice0, access_eq]; rfl : _ = _).trans (pr_sat (a.toNat * b.toInt + c.toNat * d.toInt) (by omega))
  have bS : (a.toNat * b.toInt + c.toNat * d.toInt : Int).natAbs ≤ 65280 := by omega
  rw [u]; generalize (a.toNat * b.toInt + c.toNat * d.toInt : Int) = S at *
  have t : (BitVec.ofInt 64 S).toInt = S := by rw [BitVec.toInt_ofInt, Int.bmod_def]; split <;> omega
  rw [t, show (BitVec.ofInt 64 (-2 ^ (16 - 1))).toInt = -32768 from rfl, show (BitVec.ofNat 64 (2 ^ (16 - 1) - 1)).toInt = 32767 from rfl]
  by_cases p : S < -32768 <;> by_cases q : 32767 < S <;> simp only [p, q, W.ofBool, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> rfl
theorem pe_minU (h : k ≤ 64) (x y : BitVec k) (σ) : packed_elem_op .PB_MinU x y σ = .ok (onEl k (fun a b => .mux (.op2 .ltu a b) a b) x y) σ := WP.eq (by sail_run [Sail.BitVec.length]; exact ⟨pr_min h .., rfl⟩)
theorem pe_maxU (h : k ≤ 64) (x y : BitVec k) (σ) : packed_elem_op .PB_MaxU x y σ = .ok (onEl k (fun a b => .mux (.op2 .ltu a b) b a) x y) σ := WP.eq (by sail_run [Sail.BitVec.length]; exact ⟨pr_max h .., rfl⟩)
theorem pe_subus (x y : BitVec 8) (σ) : packed_elem_op .PB_SatSubU x y σ = .ok (onEl 8 (fun a b => .mux (.op2 .ltu a b) Vec.zero (a.sub b)) x y) σ := WP.eq (by sail_run; exact ⟨pr_subus .., rfl⟩)
theorem pe_mullo (h : k ≤ 64) (x y : BitVec k) (σ) : packed_elem_op .PB_MulLow x y σ = .ok (onEl k (.op2 .mul) x y) σ := pr_mullo h x y ▸ rfl
theorem pe_mulhs (x y : BitVec 16) (σ) : packed_elem_op .PB_MulHighS x y σ = .ok (onEl 16 (fun a b => (Vec.smul 16 a b).ext 16 16) x y) σ := pr_mulhs x y ▸ rfl
theorem pe_mulhu (x y : BitVec 16) (σ) : packed_elem_op .PB_MulHighU x y σ = .ok (onEl 16 (fun a b => (E.op2 .mul a b).ext 16 16) x y) σ := pr_mulhu x y ▸ rfl
theorem pe_mulhrs (x y : BitVec 16) (σ) : packed_elem_op .PB_MulHRS x y σ = .ok (onEl 16 (fun a b => ((Vec.smul 16 a b).add (.c 0x4000)).ext 15 16) x y) σ := pr_mulhrs x y ▸ rfl
theorem pe_maddwd (x y : BitVec 32) (σ) : packed_elem_op .PB_Pmaddwd x y σ = .ok (onEl 32 (dot2 16 (Vec.smul 16)) x y) σ := pr_maddwd x y ▸ rfl
theorem pe_maddubs (x y : BitVec 16) (σ) : packed_elem_op .PB_Pmaddubsw x y σ = .ok (onEl 16 (fun a b => Vec.satS 16 (dot2 8 Vec.usmul a b)) x y) σ := pr_maddubs x y ▸ rfl
theorem pr_dpw (z x y : BitVec 32) : to_bits_truncate (l := 32) (z.toInt + (x.extractLsb' 0 16).toInt * (y.extractLsb' 0 16).toInt + (x.extractLsb' 16 16).toInt * (y.extractLsb' 16 16).toInt) =
    onEl 32 (fun a b => (E.c (z.setWidth 64)).add (dot2 16 (Vec.smul 16) a b)) x y := by
  simp only [dot2]; pr_open
  rw [pr_sx, pr_sx, pr_sx, pr_sx, ← BitVec.ofInt_mul, ← BitVec.ofInt_mul, ← BitVec.ofInt_add, BitVec.setWidth_add _ _ (by omega), setWidth_ofInt _ (show 32 ≤ 64 by omega), to_bits_truncate, pr_slice0,
    Int.add_assoc, BitVec.ofInt_add, BitVec.ofInt_toInt]; simp
theorem ternop_spec (op) (k : Nat) (f : BitVec k → BitVec k → BitVec k → BitVec k) (h : ∀ x y z σ, packed_ternary_elem op x y z σ = .ok (f x y z) σ) (n : Nat) (a b c : BitVec n) (σ) (k0 : 0 < k) :
    packed_ternop op k a b c σ = .ok (lanes n k fun j => f (a.extractLsb' (j * k) k) (b.extractLsb' (j * k) k) (c.extractLsb' (j * k) k)) σ := by
  refine WP.eq ?_
  sail_run
  refine WP.lanes (k := k) _ (count_nat _) (fun r j hj => ?_) (by sail_run; exact ⟨rfl, rfl⟩)
  sail_run using [h]
  exact ⟨congrArg _ (update_elem r k0 _ rfl rfl), rfl⟩
theorem pe_dpw (z x y : BitVec 32) (σ) : packed_ternary_elem .PT_DPWssd z x y σ = .ok (onEl 32 (fun a b => (E.c (z.setWidth 64)).add (dot2 16 (Vec.smul 16) a b)) x y) σ := pr_dpw z x y ▸ rfl
set_option hygiene false in
/-- d, v, r/m by EVEX, without a broadcast -/
macro "evex_nb " u:term : tactic => `(tactic| (
  obtain ⟨hv, -, ha8, -⟩ := ehd_lt H
  obtain ⟨r, x, b, rr, z, w, bc, v, ll, aaa, map, pp, op⟩ := h
  simp only [evexOkBin, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hl⟩, ok⟩, rfl⟩ := ok
  simp only [evexOps, EH.rm, EH.reg, regF] at *
  generalize hR : rmo x b bs 5 _ = R at *
  open_exec
  rcases evex_ll ok with rfl | rfl | rfl <;> rm_cases <;> simp only [EH.full, seval, if_true, if_false, Bool.false_eq_true] at hR
  all_goals
    vec_sem [hv, EH.vl, nb, Vec.minmax, Vec.isBcast, Option.any_some, Option.any_none, reg5_lt] at h1
    subst h1
    open_access
    refine evex_spec H hs code p F ok ?_
    run_rm [evex_elem] using [$u]
    post_plain
    first | masked_write | (rw [← BitVec.setWidth_eq (kmask _ aaa)]; masked_write)
    try rw [slice_lanes hj]))
set_option hygiene false in
macro "vex_nb " u:term : tactic => `(tactic| (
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
    vec_sem [show v < 32 by omega, nb, Vec.minmax, Vec.isBcast, Option.any_some, Option.any_none] at h1
    subst h1
    open_access
    refine vex_spec H hs code p (.inl (by dsimp only; omega)) F ok ?_
    run_rm [] using [$u]
    post_plain
    plain_write
    try rw [slice_lanes hj]))
set_option hygiene false in
/-- both sides are the same value of the same elements -/
macro "on_el" : tactic => `(tactic| (
  simp only [onEl, E.mux, dot2, Vec.smul, Vec.usmul, Vec.dot, Vec.satS, Vec.lt, Vec.zero, Nat.reduceDiv, Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd, List.range, List.range.loop, List.foldl, Bool.false_eq_true, if_false]
  elems [hr]))

end SailX86
