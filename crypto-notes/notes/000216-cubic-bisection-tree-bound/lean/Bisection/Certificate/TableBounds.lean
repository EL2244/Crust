import Bisection.Certificate.Values

/-! # The tables are lower bounds for the sums over the grid

We follow the entries through the program: the product of two rows, the weighted sum that gives `D`, the weighted sum
that gives `P`, and the sum at an edge. The program only rounds down and omits terms, all of which are nonnegative. -/

noncomputable section

open Finset

namespace Bisection.Certificate

/-- The exact sum of a list of terms. -/
def total (terms : List Term) : Grid := fun x y =>
  (terms.map fun t => vertexSum t.label t.left.value t.right.value x y).sum

theorem total_nonneg (terms : List Term) (x y : ℤ) : 0 ≤ total terms x y :=
  List.sum_nonneg <| List.forall_mem_map.2 fun t _ => vertexSum_nonneg _ t.left.value_nonneg t.right.value_nonneg x y

/-- A sum is at most a sum over the box if its terms that are not zero belong to distinct points of the box. -/
private theorem sum_le_sum_box {ι : Type} {s : Finset ι} {f : ι → ℝ} {g : ℤ → ℝ} (point : ι → ℤ)
    (distinct : ∀ i j, point i = point j → i = j) (nonneg : ∀ x, 0 ≤ g x)
    (le : ∀ i ∈ s, f i = 0 ∨ (-176 ≤ point i ∧ point i ≤ 176) ∧ f i ≤ g (point i)) :
    ∑ i ∈ s, f i ≤ ∑ x ∈ box, g x := by
  classical
  have le (i) (hi : i ∈ s.filter (f · ≠ 0)) := (le i (mem_filter.1 hi).1).resolve_left (mem_filter.1 hi).2
  rw [← sum_filter_ne_zero]
  refine (sum_le_sum fun i hi => (le i hi).2).trans ?_
  rw [← sum_image fun i _ j _ => distinct i j]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 fun i hi => mem_Icc.2 (le i hi).1) fun x _ _ => nonneg x

/-! ## The product of two rows -/

/-- The part of a term in which `x' + x'' = z`, without its two weights. -/
def Term.convolution (t : Term) (z y : ℤ) : ℝ :=
  ∑ x' ∈ box, t.left.value x' (z - x' + y) * t.right.value (z - x') (x' + y)

theorem Term.convolution_nonneg (t : Term) (z y : ℤ) : 0 ≤ t.convolution z y :=
  sum_nonneg fun _ _ => mul_nonneg (Table.value_nonneg ..) (Table.value_nonneg ..)

theorem Term.digit_mul_le (t : Term) {i j : ℕ} {z y : ℤ} (hi : i = 448 + z + y) (hj : j = 352 - z) :
    (digit (t.left.rows.row i * t.right.rows.row i) j / 2 ^ 80 : ℝ) ≤ t.convolution z y := by
  rw [(digit_mul (t.left.short i) le_rfl (t.left.small i) (t.right.small i) j).2]
  refine sum_le_sum_box (fun k : ℕ => 176 - k) (by omega)
    (fun _ => mul_nonneg (Table.value_nonneg ..) (Table.value_nonneg ..)) fun k hk => ?_
  have := mem_range.1 hk
  split
  · refine .inr ⟨by omega, ?_⟩
    rw [t.left.value_eq (i := i) (j := k), t.right.value_eq (i := i) (j := j - k)] <;> omega
  · exact .inl rfl

/-- Up to 128 products can be added before a digit overflows. -/
theorem digit_products_le {terms : List Term} (few : terms.length ≤ 128) {i j : ℕ} {z y : ℤ} (hi : i = 448 + z + y)
    (hj : j = 352 - z) :
    (digit (terms.map fun t => t.left.rows.row i * t.right.rows.row i).sum j / 2 ^ 80 : ℝ) ≤
      (terms.map (·.convolution z y)).sum := by
  rw [Spells.list_sum (fun t : Term => spells_digit (t.left.rows.row i * t.right.rows.row i)) terms fun j => ?_]
  · simp only [Nat.cast_list_sum, List.map_map, div_eq_mul_inv, ← List.sum_map_mul_right]
    exact List.sum_le_sum fun t _ => t.digit_mul_le hi hj
  · refine (Complexity.sum_map_le_length_mul (n := 2 ^ 77 - 1) fun t _ => ?_).trans_lt (by omega)
    exact Nat.le_sub_one_of_lt (digit_mul (t.left.short i) le_rfl (t.left.small i) (t.right.small i) j).1

/-- The part of a list of terms in which `x' + x'' = z`, without the noise. -/
def innerSum (terms : List Term) (z y : ℤ) : ℝ := (terms.map fun t => chance t.label (z + y) * t.convolution z y).sum

theorem innerSum_nonneg (terms : List Term) (z y : ℤ) : 0 ≤ innerSum terms z y :=
  List.sum_nonneg <| List.forall_mem_map.2 fun t _ => mul_nonneg (chance_nonneg ..) (t.convolution_nonneg z y)

theorem innerSum_by_label (terms : List Term) (z y : ℤ) : innerSum terms z y =
    (labels.map fun l => chance l (z + y) * ((terms.filter (Term.label · = l)).map (·.convolution z y)).sum).sum := by
  rw [innerSum]
  induction terms with
  | nil => simp
  | cons t terms ih =>
    rw [List.map_cons, List.sum_cons, ih]
    cases h : t.label <;> simp [labels, h] <;> ring

theorem sum_innerSum_le (terms : List Term) (x y : ℤ) (s : Finset ℤ) :
    ∑ z ∈ s, noise x z * innerSum terms z y ≤ total terms x y := by
  induction terms with
  | nil => simp [innerSum, total]
  | cons t terms ih =>
    simp only [innerSum, total, List.map_cons, List.sum_cons, mul_add, sum_add_distrib]
    refine add_le_add ?_ ih
    simp only [Term.convolution, mul_sum]
    rw [sum_comm]
    refine sum_le_sum fun x' _ => sum_le_sum_box (· - x') (by omega) (fun _ => ?_) fun z _ => ?_
    · exact mul_nonneg (mul_nonneg (mul_nonneg (noise_nonneg ..) (chance_nonneg ..)) (Table.value_nonneg ..))
        (Table.value_nonneg ..)
    by_cases inside : -176 ≤ z - x' ∧ z - x' ≤ 176
    · exact .inr ⟨inside, by simp only [add_sub_cancel, mul_assoc, le_refl]⟩
    · exact .inl (by simp [t.right.value_eq_zero (x := z - x') (z := x' + y) (by omega)])

variable (S : ℕ) {X : ℕ}

theorem small_convolve (terms : List Term) : (convolve X terms).Small := fun _ => small_roundDown _

theorem short_convolve (terms : List Term) (i : ℕ) : Short (2 * X) ((convolve X terms).row i) := fun j h =>
  short_roundDown _ j (by omega)

theorem convolve_le (terms : List Term) {i c : ℕ} {z y : ℤ} (hi : i = 448 + z + y) (hc : c = X + y) :
    entry ((convolve X terms).row i) c ≤ innerSum terms z y := by
  have skip (w n : ℕ) : (bif w.beq 0 then 0 else w.mul n) = w * n := by cases w <;> simp [Nat.beq]
  simp only [convolve, Rows.row_of, skip]
  simp only [sumOver_eq, List.map_map, Function.comp_def]
  refine (entry_combination_le (by decide) (isWeight_labelWeight · i) (fun _ => small_roundDown _) c).trans ?_
  rw [innerSum_by_label, show (i - 448 : ℤ) = z + y by omega]
  refine List.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ((entry_roundDown_le _ _).trans ?_) (chance_nonneg ..)
  generalize terms.filter _ = group
  have nonneg : ∀ v ∈ group.map (·.convolution z y), 0 ≤ v := List.forall_mem_map.2 fun t _ => t.convolution_nonneg z y
  rw [Nat.shiftRight_eq, Nat.shiftLeft_eq', digit_shiftRight, digit_shiftLeft]
  split
  · exact (digit_products_le (List.length_take_le _ _) hi (by omega)).trans
      (((List.take_sublist _ _).map _).sum_le_sum nonneg)
  · simpa using List.sum_nonneg nonneg

/-! ## The tables `D` -/

theorem small_vertexStep (sums : List (List Term)) : (vertexStep S X sums).Small := fun _ => small_roundDown _

theorem vertexStep_le (hX : X ≤ 176) (sums : List (List Term)) (b : ℕ) {r c : ℕ} (hr : r < 2 * X) (hc : c < 2 * X) :
    entry ((vertexStep S X sums).row r) (2 * X * b + c) ≤ total (nth sums b []) (X - r) (c - X) := by
  simp only [vertexStep, Rows.row_of]
  obtain hb | hb := Nat.lt_or_ge b sums.length
  · refine (areWeights_sumWeights (by omega)).entry_weighted_le (origin := 448 - X) (.skew fun i => ?_) (by omega)
      (fun i => ?_) (sum_innerSum_le _ _ _)
    · rw [Rows.row_of, Bool.cond_eq_ite]
      split
      · rw [join_map]
        exact .join (short_convolve · i) (small_convolve · i) _
      · exact .zero
    · rw [entry, Rows.digit_skew hb hc, Rows.row_of, Bool.cond_eq_ite]
      split
      · rw [join_map, digit_join_block (short_convolve · _) hb hc, nth_eq, List.getElem?_eq_getElem hb]
        exact convolve_le _ (by omega) (by omega)
      · simpa using innerSum_nonneg ..
  · refine (entry_eq_zero (short_roundDown _ _ ?_)).trans_le (total_nonneg ..)
    exact (Nat.mul_le_mul_left _ hb).trans (Nat.le_add_right _ _)

/-- After the transposition, `D (x, y)` is in the row `X + y` and the column `X - x`. -/
theorem transposed_le (hX : X ≤ 176) {sums : List (List Term)} {b c : ℕ} (hb : b < sums.length) (hc : c < 2 * X)
    (r : ℕ) :
    entry (((vertexStep S X sums).transpose (2 * X) sums.length).row r) (2 * X * b + c) ≤
      if (r - X : ℤ) ∈ box then total (nth sums b []) (X - c) (r - X) else 0 := by
  rw [entry, Rows.digit_transpose hb hc]
  by_cases hr : r < 2 * X
  · rw [ite_eq_left hr, ite_eq_left (by rw [box, mem_Icc]; omega)]
    exact vertexStep_le S hX sums b hc hr
  · rw [ite_eq_right hr, Nat.cast_zero, zero_div]
    split
    exacts [total_nonneg .., le_rfl]

/-! ## The tables `P` -/

theorem arcSum_total_nonneg (terms : List Term) (x z : ℤ) : 0 ≤ arcSum (total terms) x z :=
  sum_nonneg fun _ _ => mul_nonneg (noise_nonneg ..) (total_nonneg ..)

theorem arcStep_le (hX : X ≤ 176) {sums : List (List Term)} {b c : ℕ} (hb : b < sums.length) (hc : c < 2 * X) (i : ℕ) :
    entry ((arcStep X sums.length (vertexStep S X sums)).row i) (2 * X * b + c) ≤
      arcSum (total (nth sums b [])) (X - c) ((i + c : ℕ) - 448 - X) := by
  rw [entry, arcStep, Rows.digit_skew hb hc, Rows.row_of, Bool.cond_eq_ite]
  split
  next => simpa using arcSum_total_nonneg ..
  next inside =>
    rw [Nat.blt_eq] at inside
    refine (areWeights_valueWeights (by omega)).entry_weighted_le (origin := X)
      (F := fun y => if y ∈ box then total (nth sums b []) (X - c) y else 0) (small_vertexStep S sums).transpose rfl
      (transposed_le S hX hb hc) fun s => ?_
    refine sum_le_sum_box (fun y => y) (fun _ _ h => h) (fun _ => mul_nonneg (noise_nonneg ..) (total_nonneg ..))
      fun y _ => ?_
    split
    next hy => exact .inr ⟨mem_Icc.1 hy, le_rfl⟩
    next => exact .inl (mul_zero _)

/-- **The program bounds the sums (7.6) and (7.4) from below.** -/
theorem tablesOf_le (hX : X ≤ 176) (sums : List (List Term)) (b : ℕ) (x z : ℤ) :
    (nth (tablesOf S X sums) b .zero).value x z ≤ arcSum (total (nth sums b [])) x z := by
  have nonneg := arcSum_total_nonneg (nth sums b []) x z
  rw [nth_eq, tablesOf, getD_map_range]
  split
  case isFalse => rwa [Table.value_zero]
  case isTrue hb =>
    rw [Table.value]
    split
    case isFalse => exact nonneg
    case isTrue inside =>
      obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ 448 + x + z by omega)
      obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ 176 - x by omega)
      have bound (hc : j - (176 - X) < 2 * X) := arcStep_le S hX hb hc i
      generalize arcStep X sums.length (vertexStep S X sums) = P at bound
      have block := P.digit_block_le (width := 2 * X) b i (j - (176 - X))
      rw [hi, hj, Int.toNat_natCast, Int.toNat_natCast, ← entry]
      by_cases kept : 176 - X ≤ j ∧ j - (176 - X) < 2 * X
      · refine (entry_le_entry ?_).trans ((bound kept.2).trans_eq (by congr 1 <;> omega))
        rw [Table.digit_of, digit_shiftLeft]
        split_ifs at block ⊢ <;> omega
      · refine (entry_eq_zero ?_).trans_le nonneg
        rw [Table.digit_of, digit_shiftLeft]
        split_ifs at block ⊢ <;> omega

/-! ## The sum at an edge -/

/-- A row of one table times the matching row of the other, transposed, gives the sum over `y`. -/
theorem edgeRow_le (hX : X ≤ 176) {sums : List (List Term)} (b : ℕ) {b' r : ℕ} (hb : b' < sums.length)
    (hr : r < 2 * X) :
    (digit (((vertexStep S X sums).block (2 * X) b).row r *
      (((vertexStep S X sums).transpose (2 * X) sums.length).block (2 * X) b').row (2 * X - r)) (2 * X) / 2 ^ 80 : ℝ) ≤
      ∑ y ∈ box, total (nth sums b []) (X - r) y * total (nth sums b' []) y (X - r) := by
  rw [(digit_mul (Rows.short_block _ _ _) (by omega) (Rows.small_block _ _ _) (Rows.small_block _ _ _) _).2]
  refine sum_le_sum_box (fun c : ℕ => c - X) (by omega) (fun _ => mul_nonneg (total_nonneg ..) (total_nonneg ..))
    fun c hc => ?_
  have hc := mem_range.1 hc
  rw [ite_eq_left hc.le]
  obtain rfl | pos := c.eq_zero_or_pos
  · exact .inl (mul_eq_zero_of_right _ (entry_eq_zero (Rows.short_block _ _ _ _ le_rfl)))
  have hc' : 2 * X - c < 2 * X := by omega
  refine .inr ⟨by omega, mul_le_mul ?_ ?_ (entry_nonneg ..) (total_nonneg ..)⟩
  · exact (entry_le_entry ((Rows.digit_block_le ..).trans_eq (ite_eq_left hc))).trans (vertexStep_le S hX sums b hr hc)
  · refine (entry_le_entry ((Rows.digit_block_le ..).trans_eq (ite_eq_left hc'))).trans
      ((transposed_le S hX hb hc' _).trans_eq ?_)
    rw [ite_eq_left (by rw [box, mem_Icc]; omega)]
    congr 1 <;> omega

/-- **The program bounds the sums (7.6) and (7.5) from below.** -/
theorem edgeTotal_le (hX : X ≤ 176) (sums : List (List Term)) (pairs : List (ℕ × ℕ))
    (valid : ∀ p ∈ pairs, p.2 < sums.length) :
    κ ^ 2 * (edgeTotal S X sums pairs / 2 ^ 80) ≤
      (pairs.map fun p => edgeSum (total (nth sums p.1 [])) (total (nth sums p.2 []))).sum := by
  simp only [edgeSum, List.sum_map_mul_left]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg κ)
  simp only [edgeTotal, sumOver_eq, force_eq, Nat.cast_list_sum, List.map_map, Function.comp_def, div_eq_mul_inv,
    ← List.sum_map_mul_right]
  refine List.sum_le_sum fun p hp => sum_le_sum_box (s := range (2 * X)) (fun r : ℕ => X - r) (by omega)
    (fun _ => sum_nonneg fun _ _ => mul_nonneg (total_nonneg ..) (total_nonneg ..)) fun r hr => ?_
  have hr := mem_range.1 hr
  exact .inr ⟨by omega, edgeRow_le S hX p.1 (valid p hp) hr⟩

end Bisection.Certificate
