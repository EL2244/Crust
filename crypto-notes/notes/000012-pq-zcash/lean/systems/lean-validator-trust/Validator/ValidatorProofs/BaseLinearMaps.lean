import Validator.ValidatorProofs.Const
import Validator.ValidatorParts.LagrangeHelpers
open Finset Polynomial
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator
theorem prefs_eq (a : V) (n) : prefs a n = tab (n + 1) fun i => ∏ j ∈ range i, a[j]! := by
  induction n with
  | zero => rfl
  | succ n ih => rw [prefs, ih, tab_get _ n.lt_succ_self, ← prod_range_succ, tab, tab, Array.ofFn_succ (n := n + 1)]; rfl
theorem binvBatch_eq (a : V) : binvBatch a = binv a := by
  unfold binvBatch
  simp only [prefs_eq, tab_get _ a.size.lt_succ_self]
  split; · rfl
  rename_i z
  have : ∀ n ≤ a.size, ∀ o, backs a (tab (a.size + 1) fun i => ∏ j ∈ range i, a[j]!) n (∏ j ∈ range n, a[j]!)⁻¹ o =
      (List.range n).map (a[·]!⁻¹) ++ o := fun n => by
    induction n with
    | zero => exact fun _ _ => rfl
    | succ n ih =>
      intro h o
      have x : a[n]! ≠ 0 := prod_ne_zero_iff.mp z n (mem_range.mpr h)
      have y : ∏ j ∈ range n, a[j]! ≠ 0 := prod_ne_zero_iff.mpr fun j m => prod_ne_zero_iff.mp z j (mem_range.mpr ((mem_range.mp m).trans h))
      rw [backs, tab_get _ (by omega), prod_range_succ, mul_inv, inv_mul_cancel_right₀ x, ih (by omega), mul_right_comm, inv_mul_cancel₀ y, one_mul,
        List.range_succ, List.map_append, List.append_assoc]; rfl
  rw [this _ le_rfl]
  ext i h1 h2
  · simp
  · have : i < a.size := by simpa using h2
    simp [binv, this]
theorem binvBatch_get (a : V) (i : ℕ) : (binvBatch a)[i]! = a[i]!⁻¹ := by rw [binvBatch_eq, binv_get]
theorem lagNum_get (r) {n i} (h : i < n) : (lagNum r n)[i]! = ∏ j ∈ (range n).erase i, (r i - wt j) := by
  rw [lagNum, tab_get _ h, prod_eq, ← mul_prod_erase _ _ (mem_range.mpr h), if_pos rfl, one_mul]
  exact prod_congr rfl fun j m => by rw [if_neg (ne_of_mem_erase m), tab_get _ (mem_range.mp (mem_of_mem_erase m)), CharTwo.sub_eq_add]
theorem lag_get' (r) {n i} (h : i < n) : (lag r n)[i]! = (Lagrange.basis (range n) wt i).eval r := by
  rw [lag, lagWith, tab_get _ h, lagDen, binvBatch_get, lagNum_get _ h, lagNum_get _ h, Lagrange.basis, eval_prod, ← prod_inv_distrib, ← prod_mul_distrib]
  simp [Lagrange.basisDivisor]
theorem wt_injOn {n} (hn : n ≤ 2 ^ 16) : Set.InjOn wt (range n : Finset ℕ) := fun _ a _ b =>
  wt_inj ((mem_range.mp a).trans_le hn) ((mem_range.mp b).trans_le hn)
/-- In the form of ClaimLayer.Arith.Lg. -/
theorem lag_get [d : DecidableEq F] (r) {n i} (hn : n ≤ 2 ^ 16) (h : i < n) :
    (lag r n)[i]! = (Lagrange.basis ((range n).image wt) id (wt i)).eval r := by
  have : ((range n).image wt).erase (wt i) = ((range n).erase i).image wt := by
    ext x; simp only [mem_erase, mem_image]
    exact ⟨fun ⟨a, j, m, e⟩ => ⟨j, ⟨fun q => a (q ▸ e.symm), m⟩, e⟩, fun ⟨j, ⟨a, m⟩, e⟩ =>
      ⟨fun q => a (wt_injOn hn m (mem_range.mpr h) (e.trans q)), j, m, e⟩⟩
  rw [lag_get' r h, Lagrange.basis, Lagrange.basis, this, prod_image ((wt_injOn hn).mono (erase_subset _ _))]; rfl
@[simp] theorem lag_size (r n) : (lag r n).size = n := tab_size _ _
@[simp] theorem spans_size (q n) : (spans q n).size = 2 ^ n := by induction n <;> simp [spans, pow_succ, mul_two, *]
theorem spans_get (q) {n i} (h : i < 2 ^ n) : (spans q n)[i]! = ∑ b ∈ range n, if i.testBit b then q b else 0 := by
  induction n generalizing i with
  | zero => obtain rfl : i = 0 := by omega
            simp [spans]
  | succ n ih =>
    rw [spans, get_append, spans_size, sum_range_succ]
    split
    · rw [ih ‹_›, Nat.testBit_lt_two_pow ‹_›]; simp
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp ‹_›)
      have l : j < 2 ^ n := by omega
      rw [Nat.add_sub_cancel_left, get_map _ (by simpa), ih l, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow l]
      congr 1; exact sum_congr rfl fun b m => by rw [Nat.testBit_two_pow_add_gt (mem_range.mp m)]
theorem WT_get {q} (h : q < 2 ^ 16) : WT[q]! = wt q := by rw [WT, spans_get _ h, wt, span, sum_eq]
theorem appGo_eq (im : V) : ∀ n p w (r : F), p + n ≤ 16 → appGo (mkLin im) n p w r.lo r.hi =
    r + ∑ i ∈ range (8 * n), if ubit w i then im[8 * p + i]! else 0
  | 0, _, _, _, _ => by simp [appGo]
  | n + 1, p, w, r, h => by
    refine (appGo_eq im n (p + 1) (w >>> 8) (r + ((mkLin im)[p]!)[(w &&& 255).toNat]!) (by omega)).trans ?_
    rw [mkLin, tab_get _ (by omega), UInt64.toNat_and, show (255 : UInt64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      spans_get _ (Nat.mod_lt _ (by decide)), show 8 * (n + 1) = 8 + 8 * n by omega, sum_range_add, add_assoc]
    congr 2 <;> refine sum_congr rfl fun i m => ?_
    · simp [Nat.testBit_mod_two_pow, mem_range.mp m, ubit, -Nat.reducePow]; rfl
    · simp [ubit, mul_add, add_assoc]; rfl
theorem appLin_eq (im a) : appLin (mkLin im) a = linMap im a := by
  rw [appLin, appGo_eq im 8 8 _ _ le_rfl, show appGo _ 8 0 a.lo 0 0 = _ from appGo_eq im 8 0 a.lo 0 (by decide), linMap, linN, sum_eq,
    show 128 = 8 * 8 + 8 * 8 from rfl, sum_range_add, zero_add]
  congr 1 <;> refine sum_congr rfl fun i m => ?_ <;> simp_all [F.bit]
theorem app_PHI (a) : appLin PHI a = phi a := appLin_eq _ _
theorem app_IOT (a) : appLin IOT a = iota a := appLin_eq _ _
theorem app_TFT (a) : appLin TFT a = tf a := appLin_eq _ _
theorem app_frobT (n a) : appLin (frobT n) a = a ^ 2 ^ n := by
  rw [frobT, appLin_eq, ← linL_apply]
  exact LinearMap.congr_fun (xB.ext (f₂ := (iterateFrobenius F 2 n).toAddMonoidHom.toZModLinearMap 2) fun i => by
    rw [xB_apply, linL_apply, linMap_xb _ i.2, tab_get _ i.2, frob_eq]; rfl) a
end ByteValidator
