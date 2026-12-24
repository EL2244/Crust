import SailX86.PPerm
/-! # Shuffles: elements of Sail's results and of our selections -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

def isShort (k : Nat) : Prop := k = 8 ∨ k = 16 ∨ k = 32
theorem blk {a b : Nat} (k : Nat) (h : a < b) : a * k + k ≤ b * k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h
theorem pair_fold {N k e : Nat} (A B : Nat → BitVec k) (z : BitVec N) (m : Nat) (hb : (e + 2 * m) * k ≤ N) (l : Nat) :
    ((List.range m).foldl (fun r i => BitVec.updateSubrange' (BitVec.updateSubrange' r ((e + 2 * i) * k) k (A i)) ((e + 2 * i + 1) * k) k (B i)) z).extractLsb' (l * k) k =
      if e ≤ l ∧ l < e + 2 * m then (if (l - e) % 2 = 0 then A else B) ((l - e) / 2) else z.extractLsb' (l * k) k := by
  have ne {a b : Nat} (h : a ≠ b) : a * k + k ≤ b * k ∨ b * k + k ≤ a * k := (Nat.lt_or_gt_of_ne h).imp (blk k) (blk k)
  induction m with
  | zero => rw [if_neg (by omega)]; rfl
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases a : l = e + 2 * m + 1
    · rw [if_pos (by omega), if_neg (by omega), show (l - e) / 2 = m by omega, a]; exact slice_update_same _ _ (Nat.le_trans (blk k (by omega)) hb)
    rw [slice_update_other _ _ (ne a)]
    by_cases b : l = e + 2 * m
    · rw [if_pos (by omega), if_pos (by omega), show (l - e) / 2 = m by omega, b]; exact slice_update_same _ _ (Nat.le_trans (blk k (by omega)) hb)
    rw [slice_update_other _ _ (ne b), ih (Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) hb)]
    exact ite_congr (propext (by omega)) (fun _ => rfl) fun _ => rfl
theorem slice_unpack' {n k half j : Nat} (a b : BitVec n) (hn : isVl n) (hk : isShort k) (hh : half = 0 ∨ half = 64) (h : j < n / k) :
    (packed_unpack k half a b).extractLsb' (j * k) k = (if j % 2 = 0 then a else b).extractLsb' ((j / (128 / k) * (128 / k) + half / 64 * (128 / k / 2) + j % (128 / k) / 2) * k) k := by
  have e : packed_unpack k half a b = (List.range (n / 128)).foldl (fun r q => (List.range (64 / k)).foldl (fun r i => BitVec.updateSubrange' (BitVec.updateSubrange' r ((q * (128 / k) + 2 * i) * k) k
      (a.extractLsb' (q * 128 + half + i * k) k)) ((q * (128 / k) + 2 * i + 1) * k) k (b.extractLsb' (q * 128 + half + i * k) k)) r) 0#n := by
    unfold packed_unpack; id_open
    rw [id_range_map]; simp only [Sail.BitVec.length, tdiv_nat]
    rw [show (Int.tdiv n 128 - 1 + 1 - 0).toNat = n / 128 from count_nat _]
    refine fold_congr _ _ fun r q _ => ?_
    rw [id_range, show (Int.tdiv 64 k - 1 + 1 - 0).toNat = 64 / k from count_nat (64 / k)]
    refine fold_congr _ _ fun r i _ => ?_
    rcases hk with rfl | rfl | rfl
    all_goals
      refine (p_upd _ _ _ (by omega) (by omega) (by omega) ?_).trans (congrArg (fun x => BitVec.updateSubrange' x _ _ _) (p_upd _ _ _ (by omega) (by omega) (by omega) ?_)) <;>
        exact (extract_sym _ (by omega)).trans (congrArg (fun x => BitVec.extractLsb' x _ _) (by omega))
  rw [e]
  have d : j * k < n / 128 * 128 ∧ n / 128 * 128 ≤ n := by rcases hk with rfl | rfl | rfl <;> rcases hn with rfl | rfl | rfl <;> omega
  generalize n / 128 = c at d
  induction c with
  | zero => omega
  | succ c ih =>
    rw [List.range_succ (n := c), List.foldl_append, List.foldl_cons, List.foldl_nil, pair_fold _ _ _ _ (by rcases hk with rfl | rfl | rfl <;> omega)]
    split
    · rcases hk with rfl | rfl | rfl <;> rcases hh with rfl | rfl <;> simp only [Nat.reduceDiv] at * <;> by_cases o : j % 2 = 0 <;>
        first | rw [if_pos o, if_pos (by omega)] | rw [if_neg o, if_neg (by omega)]
      all_goals exact congrArg (fun x => BitVec.extractLsb' x _ _) (by omega)
    · exact ih (by rcases hk with rfl | rfl | rfl <;> omega)

theorem eval_pick' {y : BitVec N} {w len : Nat} (hw : w = 32 ∧ 2 ≤ len ∧ len ≤ 5 ∨ w = 16 ∧ 3 ≤ len ∧ len ≤ 6 ∨ w = 8 ∧ 4 ≤ len ∧ len ≤ 7)
    (ht : ∀ i, i * 64 < w * 2 ^ len → (t.getD i (.c 0)).eval reg ld = y.extractLsb' (i * 64) 64) :
    ((Vec.pick t w x lo len).eval sym nx reg ld).setWidth w = y.extractLsb' ((x.eval sym nx reg ld).toNat >>> lo % 2 ^ len * w) w := by
  have : w = 32 ∧ (len = 2 ∨ len = 3 ∨ len = 4 ∨ len = 5) ∨ w = 16 ∧ (len = 3 ∨ len = 4 ∨ len = 5 ∨ len = 6) ∨ w = 8 ∧ (len = 4 ∨ len = 5 ∨ len = 6 ∨ len = 7) := by omega
  clear hw
  rcases this with ⟨rfl, rfl | rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl | rfl⟩
  all_goals
    simp (disch := omega) only [Vec.pick, Nat.reduceEqDiff, if_false, Nat.reduceDiv, show Nat.log2 2 = 1 by decide, show Nat.log2 4 = 2 by decide, show Nat.log2 8 = 3 by decide, show Nat.log2 16 = 4 by decide,
      show Nat.log2 32 = 5 by decide, Nat.reduceSub, ours, eval_sel, nat_ext, Nat.shiftRight_add, Op.eval, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    generalize (x.eval sym nx reg ld).toNat >>> lo = q
    simp only [Nat.shiftRight_eq_div_pow]
    rw [ht _ (by omega), if_pos (by omega)]
    ext i hi; simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight]
    rw [decide_eq_true hi, decide_eq_true (by omega : i < 64), decide_eq_true (by omega)]; simp only [Bool.true_and]; congr 1; omega
/-- the number in the element j of y, as pick reads it from the lane -/
theorem index_eq {n w j : Nat} (y : BitVec n) (hw : isShort w) (len : Nat) (h : len ≤ w) :
    (y.extractLsb' (j * w / 64 * 64) 64).toNat >>> (j * w % 64) % 2 ^ len = (y.extractLsb' (j * w) w).toNat % 2 ^ len := by
  have a : j * w % 64 + w ≤ 64 := by rcases hw with rfl | rfl | rfl <;> omega
  have := slice_slice (i := j * w / 64 * 64) (j := j * w % 64) (k := w) (m := 64) y a
  rw [show j * w / 64 * 64 + j * w % 64 = j * w by omega] at this
  rw [← this, BitVec.extractLsb'_toNat (j * w % 64), Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 h)]
theorem perm_done {n w j c e a : Nat} {o : Operand} {s y : BitVec n} (hj : j < n / w) (hn : isVl n) (hw : isShort w) (hc : c = n / 64) (he : e = (n / w).log2) (h32 : w = 32 → n ≠ 128)
    (hx : ∀ i < n / 64, (Vec.el (.v a n) 64 i).eval sym nx reg ld = y.extractLsb' (i * 64) 64) (h1 : ∀ i < n / 64, (Vec.el o 64 i).eval sym nx reg ld = s.extractLsb' (i * 64) 64) :
    ((Vec.pick (Vec.table o c) w (Vec.lane (.v a n) w (j * w / 64)) (j * w % 64) e).eval sym nx reg ld).setWidth w = (packed_permute w s y).extractLsb' (j * w) w := by
  have p : 2 ^ e = n / w ∧ e ≤ w ∧ w * 2 ^ e = n ∧ 0 < w ∧ (w = 32 ∧ 2 ≤ e ∧ e ≤ 5 ∨ w = 16 ∧ 3 ≤ e ∧ e ≤ 6 ∨ w = 8 ∧ 4 ≤ e ∧ e ≤ 7) := by
    subst he; rcases hn with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;> decide
  subst hc
  rw [slice_permute _ _ p.2.2.2.1 hj, eval_pick' (y := s) p.2.2.2.2 fun i hi => by
    have : i < n / 64 := by rcases hn with rfl | rfl | rfl <;> omega
    rw [eval_table (sym := sym) (nx := nx) _ this, h1 i this]]
  rw [show Vec.lane (.v a n) w (j * w / 64) = Vec.el (.v a n) 64 (j * w / 64) from rfl, hx _ (by rcases hn with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;> omega), index_eq _ hw _ p.2.1, p.1]
theorem perm64_done {n j c e : Nat} {o : Operand} {x : E} {s y : BitVec n} (hj : j < n / 64) (hn : isVl n) (hc : c = n / 64) (he : e = (n / 64).log2)
    (hx : x.eval sym nx reg ld = y.extractLsb' (j * 64) 64) (h1 : ∀ i < n / 64, (Vec.el o 64 i).eval sym nx reg ld = s.extractLsb' (i * 64) 64) :
    ((Vec.pick (Vec.table o c) 64 x (j * 64 % 64) e).eval sym nx reg ld).setWidth 64 = (packed_permute 64 s y).extractLsb' (j * 64) 64 := by
  subst hc he
  have p : 2 ^ (n / 64).log2 = n / 64 ∧ (n / 64).log2 ≤ 64 ∧ 0 < n / 64 := by rcases hn with rfl | rfl | rfl <;> decide
  simp only [slice_permute _ _ (show 0 < 64 by decide) hj, Vec.pick, if_true, eval_sel, ours, hx, nat_ext _ _ _ p.2.1, Nat.mul_mod_left, Nat.shiftRight_zero, p.1, BitVec.setWidth_eq]
  rw [eval_table (sym := sym) (nx := nx) _ (Nat.mod_lt _ p.2.2), h1 _ (Nat.mod_lt _ p.2.2)]
theorem perm2w_done {n w j c e a : Nat} {o1 o2 : Operand} {s t y : BitVec n} (hj : j < n / w) (hn : isVl n) (hw : isShort w) (hc : c = n / 64) (he : e = (n / w).log2 + 1)
    (hx : ∀ i < n / 64, (Vec.el (.v a n) 64 i).eval sym nx reg ld = y.extractLsb' (i * 64) 64)
    (h1 : ∀ i < n / 64, (Vec.el o1 64 i).eval sym nx reg ld = s.extractLsb' (i * 64) 64) (h2 : ∀ i < n / 64, (Vec.el o2 64 i).eval sym nx reg ld = t.extractLsb' (i * 64) 64) :
    ((Vec.pick (Vec.table o1 c ++ Vec.table o2 c) w (Vec.lane (.v a n) w (j * w / 64)) (j * w % 64) e).eval sym nx reg ld).setWidth w = (packed_permute2 w s t y).extractLsb' (j * w) w := by
  have p : 2 ^ e = 2 * (n / w) ∧ e ≤ w ∧ w * 2 ^ e = 2 * n ∧ 0 < w ∧ (w = 32 ∧ 2 ≤ e ∧ e ≤ 5 ∨ w = 16 ∧ 3 ≤ e ∧ e ≤ 6 ∨ w = 8 ∧ 4 ≤ e ∧ e ≤ 7) := by
    subst he; rcases hn with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;> decide
  subst hc
  rw [slice_permute2 _ _ _ p.2.2.2.1 hj, eval_pick' (y := t ++ s) p.2.2.2.2 fun i hi => by
    have n64 : n % 64 = 0 := by rcases hn with rfl | rfl | rfl <;> rfl
    by_cases l : i < n / 64
    · rw [getD_left (by rwa [length_table]), eval_table (sym := sym) (nx := nx) _ l, h1 i l, slice_app_lo _ _ (by omega)]
    · rw [getD_right (by rw [length_table]; omega), length_table, eval_table (sym := sym) (nx := nx) _ (by omega), h2 _ (by omega), slice_app_hi _ _ (by omega)]; congr 1; omega]
  rw [show Vec.lane (.v a n) w (j * w / 64) = Vec.el (.v a n) 64 (j * w / 64) from rfl, hx _ (by rcases hn with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;> omega), index_eq _ hw _ p.2.1, p.1]
  have := Nat.mod_lt (y.extractLsb' (j * w) w).toNat (show 0 < 2 * (n / w) by omega)
  generalize (y.extractLsb' (j * w) w).toNat % (2 * (n / w)) = i at *
  clear p he hx h1 h2
  rcases hn with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;> split <;>
    first | (rw [slice_app_hi _ _ (by omega)]; congr 1; omega) | (rw [slice_app_lo _ _ (by omega)]; congr 1; omega)

end SailX86
