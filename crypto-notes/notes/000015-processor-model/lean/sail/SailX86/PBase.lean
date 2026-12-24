import SailX86.Vec
/-! # Permutations: elements of Sail's results and of our selections -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

set_option maxHeartbeats 400000
set_option maxRecDepth 20000
macro "id_open" : tactic => `(tactic| simp only [Id.run, bind_pure_comp, map_pure, bind_pure, pure_bind])
theorem p_upd (r : BitVec n) {k j : Nat} (v : BitVec k) {m : Nat} (w : BitVec m) {hi lo : Nat} (e : m = hi - lo + 1) (a : lo = j * k) (b : m = k) (c : w.setWidth k = v) :
    Sail.BitVec.updateSubrange r hi lo (w.setWidth _) = BitVec.updateSubrange' r (j * k) k v := by
  subst b a c; rw [update_sym _ _ e.symm, BitVec.setWidth_eq]
theorem slice_permute {n k j : Nat} (s x : BitVec n) (k0 : 0 < k) (h : j < n / k) :
    (packed_permute k s x).extractLsb' (j * k) k = s.extractLsb' ((x.extractLsb' (j * k) k).toNat % (n / k) * k) k := by
  suffices packed_permute k s x = lanes n k fun j => s.extractLsb' ((x.extractLsb' (j * k) k).toNat % (n / k) * k) k by rw [this, slice_lanes h]
  unfold packed_permute; id_open
  refine id_lanes _ (count_nat _) fun r j _ => ?_
  refine (update_elem r k0 _ rfl rfl).trans (congrArg _ ?_)
  rw [velem_eq _ k0, velem_eq _ k0]; rfl
theorem blend_bool (a b : BitVec n) (c : Bool) : blend a b (bool_to_bit c) = if c then b else a := by
  have s1 : (1#1).signExtend n = BitVec.allOnes n := by ext i hi; simp [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_signExtend, hi]
  have s0 : (0#1).signExtend n = 0#n := by ext i hi; simp [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_signExtend]
  cases c
  · show (a &&& ~~~((0#1).signExtend n)) ||| (b &&& (0#1).signExtend n) = a
    simp [s0]
  · show (a &&& ~~~((1#1).signExtend n)) ||| (b &&& (1#1).signExtend n) = b
    simp [s1]
theorem slice_permute2 {n k j : Nat} (s t x : BitVec n) (k0 : 0 < k) (h : j < n / k) :
    (packed_permute2 k s t x).extractLsb' (j * k) k =
      (if n / k ≤ (x.extractLsb' (j * k) k).toNat % (2 * (n / k)) then t else s).extractLsb' ((x.extractLsb' (j * k) k).toNat % (2 * (n / k)) % (n / k) * k) k := by
  suffices packed_permute2 k s t x = lanes n k fun j => (if n / k ≤ (x.extractLsb' (j * k) k).toNat % (2 * (n / k)) then t else s).extractLsb'
    ((x.extractLsb' (j * k) k).toNat % (2 * (n / k)) % (n / k) * k) k by rw [this, slice_lanes h]
  unfold packed_permute2; id_open
  refine id_lanes _ (count_nat _) fun r j _ => ?_
  rw [blend_bool, ← apply_ite (BitVec.setWidth _)]
  refine (update_elem r k0 _ rfl rfl).trans (congrArg _ ?_)
  rw [velem_eq _ k0, velem_eq _ k0, velem_eq _ k0, apply_ite (BitVec.extractLsb' _ _)]
  exact ite_congr (propext (decide_eq_true_iff.trans Int.ofNat_le)) (fun _ => rfl) fun _ => rfl
theorem two_bits (imm : BitVec 8) : ∀ i < 4, (Sail.BitVec.extractLsb imm ((i : Nat) * 2 + 1 : Int).toNat ((i : Nat) * 2 : Int).toNat).toNat = imm.toNat >>> (2 * i) % 4 := by
  intro i hi; rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> rfl
theorem pshufd_eq (s : BitVec 128) (imm : BitVec 8) : packed_lane_imm_elem .PLI_Pshufd s imm = lanes 128 32 fun i => s.extractLsb' (imm.toNat >>> (2 * i) % 4 * 32) 32 := by
  unfold packed_lane_imm_elem; id_open
  refine id_lanes _ rfl fun r j hj => ?_
  refine (p_upd r _ _ (by omega) (by omega) rfl ?_)
  rw [velem_eq _ (by omega), ← two_bits imm j hj]; exact BitVec.setWidth_eq _
theorem slice_pshufd {n j : Nat} (s : BitVec n) (imm : BitVec 8) (hn : n % 128 = 0) (h : j < n / 32) :
    (packed_lane_imm_op .PLI_Pshufd s imm).extractLsb' (j * 32) 32 = s.extractLsb' ((j / 4 * 4 + imm.toNat >>> (2 * (j % 4)) % 4) * 32) 32 := by
  have : packed_lane_imm_op .PLI_Pshufd s imm = lanes n 128 fun i => packed_lane_imm_elem .PLI_Pshufd (s.extractLsb' (i * 128) 128) imm := ?_
  · rw [this, show j * 32 = j / 4 * 128 + j % 4 * 32 by omega, ← slice_slice (m := 128) _ (by omega), slice_lanes (by omega), pshufd_eq, slice_lanes (by omega), slice_slice _ (by omega)]
    congr 1; omega
  · unfold packed_lane_imm_op; id_open
    refine id_lanes _ (count_nat _) fun r j _ => ?_
    refine (p_upd r _ _ (by omega) (by omega) rfl ?_)
    rw [velem_eq _ (by omega)]; exact BitVec.setWidth_eq _
theorem permq256_eq (s : BitVec 256) (imm : BitVec 8) : avx_vpermq_imm_256 s imm = lanes 256 64 fun i => s.extractLsb' (imm.toNat >>> (2 * i) % 4 * 64) 64 := by
  unfold avx_vpermq_imm_256; id_open
  refine id_lanes _ rfl fun r j hj => ?_
  refine (p_upd r _ _ (by omega) (by omega) (by omega) ?_)
  rw [← two_bits imm j hj]; exact extract_sym _ (by omega)
theorem slice_permq256 {j : Nat} (s : BitVec 256) (imm : BitVec 8) (h : j < 4) :
    (avx_vpermq_imm_256 s imm).extractLsb' (j * 64) 64 = s.extractLsb' ((j / 4 * 4 + imm.toNat >>> (2 * (j % 4)) % 4) * 64) 64 := by
  rw [permq256_eq, slice_lanes (by omega), show j / 4 = 0 by omega, show j % 4 = j by omega]; simp
theorem slice_permq512 {j : Nat} (s : BitVec 512) (imm : BitVec 8) (h : j < 8) :
    (avx_vpermq_imm_512 s imm).extractLsb' (j * 64) 64 = s.extractLsb' ((j / 4 * 4 + imm.toNat >>> (2 * (j % 4)) % 4) * 64) 64 := by
  show (avx_vpermq_imm_256 (s.extractLsb' 256 256) imm ++ avx_vpermq_imm_256 (s.extractLsb' 0 256) imm).extractLsb' _ _ = _
  by_cases c : j < 4
  · rw [slice_app_lo _ _ (by omega), slice_permq256 _ _ c, slice_slice _ (by omega), Nat.zero_add]
  · rw [slice_app_hi _ _ (by omega), show j * 64 - 256 = (j - 4) * 64 by omega, slice_permq256 _ _ (by omega), slice_slice _ (by omega), show (j - 4) % 4 = j % 4 by omega]
    congr 1; omega
theorem velem_bits_eq (x : BitVec n) (i : BitVec m) {k : Nat} (k0 : 0 < k) : velem_bits k x i = x.extractLsb' (i.toNat * k) k := velem_eq (j := i.toNat) x k0
theorem slice_permq {j : Nat} (s : BitVec 256) (imm : BitVec 8) (h : j < 4) :
    (avx_vpermq s imm).extractLsb' (j * 64) 64 = s.extractLsb' ((j / 4 * 4 + imm.toNat >>> (2 * (j % 4)) % 4) * 64) 64 := by
  unfold avx_vpermq
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
    simp (disch := omega) only [velem_bits_eq, slice_app_lo, slice_app_hi, slice_whole, Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.zero_add] <;> rfl
theorem slice_funnel {n j : Nat} (a b : BitVec n) (c : Nat) (h : j < n / 64) :
    (packed_funnel_shr_imm 64 a b c).extractLsb' (j * 64) 64 = a.extractLsb' (j * 64) 64 >>> (c % 64) ||| b.extractLsb' (j * 64) 64 <<< (64 - c % 64) := by
  suffices packed_funnel_shr_imm 64 a b c = lanes n 64 fun j => a.extractLsb' (j * 64) 64 >>> (c % 64) ||| b.extractLsb' (j * 64) 64 <<< (64 - c % 64) by rw [this, slice_lanes h]
  unfold packed_funnel_shr_imm; id_open
  refine id_lanes _ (count_nat _) fun r j _ => ?_
  refine (update_elem r (by omega) _ rfl rfl).trans (congrArg _ ?_)
  rw [velem_eq _ (by omega), velem_eq _ (by omega), velem_eq _ (by omega)]
  show ((b.extractLsb' (j * 64) 64 ++ a.extractLsb' (j * 64) 64) >>> (c % 64)).extractLsb' 0 64 = _
  generalize a.extractLsb' (j * 64) 64 = x; generalize b.extractLsb' (j * 64) 64 = y
  have := Nat.mod_lt c (show 0 < 64 by omega); generalize c % 64 = k at *
  ext i hi; simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and, Nat.zero_add]
  by_cases l : k + i < 64
  · simp [l, show i < 64 - k by omega]
  · simp [l, show ¬ i < 64 - k by omega, BitVec.getLsbD_of_ge x _ (Nat.le_of_not_lt l), show k + i - 64 = i - (64 - k) by omega]
theorem pshufb_eq (s c : BitVec 128) : pshufb s c = lanes 128 8 fun i => if c.getLsbD (i * 8 + 7) then 0#8 else s.extractLsb' ((c.extractLsb' (i * 8) 4).toNat * 8) 8 := by
  unfold pshufb; id_open
  refine id_lanes _ rfl fun r j hj => ?_
  rw [← BitVec.setWidth_and]
  refine (p_upd r _ _ (by omega) (by omega) rfl ?_)
  rw [BitVec.setWidth_eq, velem_bits_eq _ _ (by omega), velem_eq _ (by omega), access_eq, slice_slice _ (by omega), Int.toNat_natCast]
  have e : (Sail.BitVec.extractLsb (c.extractLsb' (j * 8) 8) 3 0) = c.extractLsb' (j * 8) 4 := slice_slice (j := 0) (k := 4) c (by omega)
  rw [e]
  rcases bv1 (c.extractLsb' (j * 8 + 7) 1) with z | z <;> rw [z]
  · rw [if_neg (by rw [← access_lsb, z]; decide)]; exact BitVec.and_allOnes
  · rw [if_pos (by rw [← access_lsb, z])]; exact BitVec.and_zero
theorem tern_bit {n i : Nat} (a b c : BitVec n) (imm : BitVec 8) (h : i < n) :
    (vpternlog a b c imm).getLsbD i = imm.toNat.testBit (4 * (a.getLsbD i).toNat + 2 * (b.getLsbD i).toNat + (c.getLsbD i).toNat) := by
  have e : vpternlog a b c imm = lanes n 1 fun i => imm.extractLsb' (4 * (a.getLsbD i).toNat + 2 * (b.getLsbD i).toNat + (c.getLsbD i).toNat) 1 := ?_
  · rw [e]
    have := congrArg (·.getLsbD 0) (slice_lanes (n := n) (k := 1) (j := i) (g := fun i => imm.extractLsb' (4 * (a.getLsbD i).toNat + 2 * (b.getLsbD i).toNat + (c.getLsbD i).toNat) 1) (by omega))
    simpa [BitVec.getLsbD] using this
  · unfold vpternlog; id_open
    refine id_lanes _ (by rw [Nat.div_one]; exact count_nat _) fun r j _ => ?_
    have o (x : BitVec n) : x.extractLsb' j 1 = BitVec.ofBool (x.getLsbD j) := by ext i hi; obtain rfl : i = 0 := by omega
                                                                                  simp [← BitVec.getLsbD_eq_getElem]
    simp only [Int.toNat_natCast, access_eq, o, Nat.mul_one]
    cases a.getLsbD j <;> cases b.getLsbD j <;> cases c.getLsbD j <;> rfl

theorem id_range_map {β : Type} (lo hi : Int) (b : β) (f : Int → β → β) :
    (forIn (m := Id) ({ start := lo, stop := hi, step := 1, step_pos := by decide } : IntRange) b fun i r => ForInStep.yield <$> (f i r : Id β)) =
      (List.range (hi + 1 - lo).toNat).foldl (fun r (j : Nat) => f (lo + j) r) b := id_range lo hi b f
theorem slice_unpack {n k half j : Nat} (a b : BitVec n) (hn : n = 128 ∨ n = 256 ∨ n = 512) (hk : k = 64 ∧ (half = 0 ∨ half = 64) ∨ k = 16 ∧ half = 0 ∧ n ≤ 256) (h : j < n / k) :
    (packed_unpack k half a b).extractLsb' (j * k) k = (if j % 2 = 0 then a else b).extractLsb' ((j / (128 / k) * (128 / k) + half / 64 * (128 / k / 2) + j % (128 / k) / 2) * k) k := by
  unfold packed_unpack; id_open
  rcases hk with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl, l⟩ <;> rcases hn with rfl | rfl | rfl <;> (try omega) <;>
    simp (disch := omega) only [id_range, id_range_map, Sail.BitVec.length, List.range, List.range.loop, List.foldl, sail_simp, seval]
  all_goals
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 := by omega
    repeat' rcases this with rfl | this
    all_goals first | omega | simp (disch := omega) only [slice_update_same, slice_update_other, seval, if_true, if_false]

/-! ## Ours -/

theorem eval_table (o : Operand) (h : i < n) : ((Vec.table o n).getD i (.c 0)).eval reg ld = (Vec.el o 64 i).eval sym nx reg ld := by
  simp only [Vec.table, List.getD, List.getElem?_map, List.getElem?_range h, Option.map_some, Option.getD_some, Vec.el, if_true]
  cases o <;> first | rfl | (simp only [Vec.lane]; split <;> rfl)
theorem length_table : (Vec.table o n).length = n := by simp [Vec.table]
theorem eval_sel : (E.sel x t).eval sym nx reg ld = (t.getD (x.eval sym nx reg ld).toNat (.c 0)).eval reg ld := rfl
theorem nat_ext (x : W) (lo n : Nat) (h : n ≤ 64) : ((x.extractLsb' lo n).setWidth 64).toNat = x.toNat >>> lo % 2 ^ n := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by omega) h))]; rfl
/-- pick of elements narrower than a lane; y: the table as one vector -/
theorem eval_pick {y : BitVec N} {w len : Nat} (hw : w = 32 ∧ len = 3 ∨ w = 8 ∧ len = 4) (ht : ∀ i, i * 64 < w * 2 ^ len → (t.getD i (.c 0)).eval reg ld = y.extractLsb' (i * 64) 64) :
    ((Vec.pick t w x lo len).eval sym nx reg ld).setWidth w = y.extractLsb' ((x.eval sym nx reg ld).toNat >>> lo % 2 ^ len * w) w := by
  rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    simp (disch := omega) only [Vec.pick, Nat.reduceEqDiff, if_false, Nat.reduceDiv, show Nat.log2 2 = 1 by decide, show Nat.log2 8 = 3 by decide, show Nat.log2 32 = 5 by decide, Nat.reduceSub, ours, eval_sel, nat_ext,
      Nat.shiftRight_add, Op.eval, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    generalize (x.eval sym nx reg ld).toNat >>> lo = q
    simp only [Nat.shiftRight_eq_div_pow]
    rw [ht _ (by omega), if_pos (by omega)]
    ext i hi; simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight]
    rw [decide_eq_true hi, decide_eq_true (by omega : i < 64), decide_eq_true (by omega)]; simp only [Bool.true_and]; congr 1; omega

end SailX86
