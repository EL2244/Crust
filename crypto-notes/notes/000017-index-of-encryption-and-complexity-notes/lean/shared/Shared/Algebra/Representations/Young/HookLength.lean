import Shared.Algebra.Representations.Young.Tableaux

/-! # The hook length formula

The proof is that of Greene, Nijenhuis and Wilf. A walk steps from a cell to a uniform other cell of its hook until it
reaches a corner. Summed over all starting cells, the probability of ending at a given corner is the factor by which
removing that corner lowers the product of the hook lengths. So these factors add up to the number of cells. -/

open Finset
open scoped Nat

namespace YoungDiagram

variable {μ : YoungDiagram} {c x : ℕ × ℕ} {i j a : ℕ}

theorem hookLength_add (h : (i, j) ∈ μ) : μ.hookLength (i, j) + i + j + 1 = μ.rowLen i + μ.colLen j := by
  have hr := mem_iff_lt_rowLen.1 h
  have hc := mem_iff_lt_colLen.1 h
  have : {x ∈ μ.cells | (i, j) ≤ x ∧ (x.1 = i ∨ x.2 = j)} = {i} ×ˢ Ico j (μ.rowLen i) ∪ Ico (i + 1) (μ.colLen j) ×ˢ {j} := by
    ext ⟨a, b⟩
    simp only [mem_filter, mem_cells, mem_union, mem_product, mem_singleton, mem_Ico, Prod.mk_le_mk]
    rcases eq_or_ne a i with rfl | ha
    · rw [mem_iff_lt_rowLen]; omega
    · rcases eq_or_ne b j with rfl | hb <;> rw [mem_iff_lt_colLen] <;> omega
  rw [hookLength, this, card_union_of_disjoint (disjoint_product.2 (.inl (by simp)))]
  simp only [card_product, card_singleton, Nat.card_Ico]
  omega

theorem hookLength_pos (h : c ∈ μ) : 0 < μ.hookLength c := card_pos.2 ⟨c, mem_filter.2 ⟨h, le_rfl, .inl rfl⟩⟩

theorem hookLength_eq_one_iff (h : c ∈ μ) : μ.hookLength c = 1 ↔ c ∈ μ.corners := by
  obtain ⟨i, j⟩ := c
  have := hookLength_add h
  have := mem_iff_lt_rowLen.1 h
  have := mem_iff_lt_colLen.1 h
  rw [mem_corners, and_iff_right h, mem_iff_lt_colLen, mem_iff_lt_rowLen]
  dsimp only
  omega

theorem hookLength_erase (hc : c ∈ μ.corners) (hx : x ∈ μ) :
    (μ.erase c).hookLength x + (if c.1 = x.1 ∨ c.2 = x.2 then 1 else 0) = μ.hookLength x := by
  rw [hookLength, hookLength, cells_erase hc, filter_erase]
  split_ifs with h
  · refine Finset.card_erase_add_one (mem_filter.2 ⟨mem_of_mem_corners hc, ?_, h⟩)
    have := (mem_corners_iff_maximal.1 hc).2 x hx
    simp only [Prod.le_def, Prod.ext_iff] at this ⊢
    omega
  · rw [erase_eq_of_notMem fun hm => h (mem_filter.1 hm).2.2, add_zero]

namespace HookWalk

/-- The number of cells to which the walk can step. -/
def steps (μ : YoungDiagram) (i j : ℕ) : ℚ := μ.hookLength (i, j) - 1

/-- The sum of the weights of the rows (or columns) from `i` on, when the walk ends in row `a`. -/
def total (s : ℕ → ℚ) (a i : ℕ) : ℚ := if i ≤ a then ∏ k ∈ Ico i a, (1 + (s k)⁻¹) else 0

/-- The weight of row (or column) `i`. -/
def weight (s : ℕ → ℚ) (a i : ℕ) : ℚ := total s a i - total s a (i + 1)

/-- The probability that the walk from `x` ends at the corner `c` is the weight of its row times that of its column. -/
def prob (μ : YoungDiagram) (c x : ℕ × ℕ) : ℚ := weight (steps μ · c.2) c.1 x.1 * weight (steps μ c.1) c.2 x.2

theorem weight_of_lt (s : ℕ → ℚ) (h : a < i) : weight s a i = 0 := by
  rw [weight, total, total, ite_eq_right (by omega), ite_eq_right (by omega), sub_self]

theorem prob_of_not_le (h : ¬x ≤ c) : prob μ c x = 0 := by
  rcases not_and_or.1 h with h | h <;> simp [prob, weight_of_lt _ (not_le.1 h)]

theorem sum_weight (s : ℕ → ℚ) {N : ℕ} (h : a < N) (i : ℕ) : ∑ k ∈ Ico i N, weight s a k = total s a i := by
  induction hd : N - i generalizing i with
  | zero => rw [Ico_eq_empty (by omega), sum_empty, total, ite_eq_right (by omega)]
  | succ d ih => rw [sum_eq_sum_Ico_succ_bot (by omega), ih _ (by omega), weight, sub_add_cancel]

theorem mul_weight {s : ℕ → ℚ} (hi : i ≤ a) (h : s i = 0 ↔ i = a) : s i * weight s a i = total s a (i + 1) := by
  rcases hi.lt_or_eq with hlt | rfl
  · have := mt h.1 hlt.ne
    rw [weight, total, total, ite_eq_left hi, ite_eq_left (Nat.succ_le_of_lt hlt), prod_eq_prod_Ico_succ_bot hlt]
    linear_combination (∏ k ∈ Ico (i + 1) a, (1 + (s k)⁻¹)) * mul_inv_cancel₀ this
  · simp [h.2 rfl, total]

theorem steps_eq (h : (i, j) ∈ μ) : steps μ i j = μ.rowLen i + μ.colLen j - i - j - 2 := by
  have : (μ.hookLength (i, j) + i + j + 1 : ℚ) = μ.rowLen i + μ.colLen j := by exact_mod_cast hookLength_add h
  rw [steps]
  linarith

theorem steps_eq_zero_iff (h : (i, j) ∈ μ) : steps μ i j = 0 ↔ (i, j) ∈ μ.corners := by
  rw [steps, sub_eq_zero, Nat.cast_eq_one, hookLength_eq_one_iff h]

theorem steps_eq_zero_iff_eq (hc : c ∈ μ.corners) (h : (i, j) ≤ c) : steps μ i j = 0 ↔ (i, j) = c :=
  (steps_eq_zero_iff (mem_of_le h (mem_of_mem_corners hc))).trans
    ⟨fun hx => ((mem_corners_iff_maximal.1 hx).2 c (mem_of_mem_corners hc) h).symm, fun e => e ▸ hc⟩

/-- The numbers `prob` obey the rule of the walk. -/
theorem steps_mul_prob (hc : c ∈ μ.corners) : steps μ i j * prob μ c (i, j) =
    ∑ k ∈ Ico (i + 1) (μ.colLen j), prob μ c (k, j) + ∑ k ∈ Ico (j + 1) (μ.rowLen i), prob μ c (i, k) := by
  by_cases h : (i, j) ≤ c
  · obtain ⟨a, b⟩ := c
    obtain ⟨hi, hj⟩ : i ≤ a ∧ j ≤ b := h
    have hm := mem_of_mem_corners hc
    have h₁ := up_left_mem _ hi le_rfl hm
    have h₂ := up_left_mem _ le_rfl hj hm
    have hs : steps μ i j = steps μ i b + steps μ a j := by
      linarith [steps_eq h₁, steps_eq h₂, steps_eq hm, steps_eq (up_left_mem _ hi hj hm), (steps_eq_zero_iff hm).2 hc]
    simp only [prob, ← sum_mul, ← mul_sum]
    rw [sum_weight _ (mem_iff_lt_colLen.1 h₂), sum_weight _ (mem_iff_lt_rowLen.1 h₁), hs,
      ← mul_weight hi (by simpa using steps_eq_zero_iff_eq (i := i) (j := b) hc ⟨hi, le_rfl⟩),
      ← mul_weight hj (by simpa using steps_eq_zero_iff_eq (i := a) (j := j) hc ⟨le_rfl, hj⟩)]
    ring
  · rw [prob_of_not_le h, mul_zero, sum_eq_zero, sum_eq_zero, add_zero] <;>
      refine fun k hk => prob_of_not_le fun hle => h (le_trans ?_ hle) <;>
      simp [Nat.le_of_succ_le (mem_Ico.1 hk).1]

/-- The walk ends at some corner. -/
theorem sum_prob (h : (i, j) ∈ μ) : ∑ c ∈ μ.corners, prob μ c (i, j) = 1 := by
  induction hd : μ.card - (i + j) using Nat.strong_induction_on generalizing i j with | _ d ih => ?_
  by_cases hx : (i, j) ∈ μ.corners
  · rw [sum_eq_single_of_mem _ hx fun c hc hne =>
      prob_of_not_le (mt ((mem_corners_iff_maximal.1 hx).2 c (mem_of_mem_corners hc)) hne)]
    simp [prob, weight, total]
  · have hlt : i + j < μ.card := add_lt_card h
    refine mul_left_cancel₀ (mt (steps_eq_zero_iff h).1 hx) ?_
    rw [mul_sum, sum_congr rfl fun c hc => steps_mul_prob hc, sum_add_distrib, sum_comm, sum_comm (s := μ.corners),
      sum_congr rfl fun k (hk : k ∈ Ico (i + 1) (μ.colLen j)) =>
        ih _ (by have := mem_Ico.1 hk; omega) (mem_iff_lt_colLen.2 (mem_Ico.1 hk).2) rfl,
      sum_congr rfl fun k (hk : k ∈ Ico (j + 1) (μ.rowLen i)) =>
        ih _ (by have := mem_Ico.1 hk; omega) (mem_iff_lt_rowLen.2 (mem_Ico.1 hk).2) rfl]
    simp only [sum_const, Nat.card_Ico, nsmul_eq_mul]
    rw [Nat.cast_sub (mem_iff_lt_colLen.1 h), Nat.cast_sub (mem_iff_lt_rowLen.1 h), steps_eq h]
    push_cast
    ring

/-- Removing a corner lowers the hook lengths in its row and in its column. -/
theorem prod_hookLength_eq (hc : c ∈ μ.corners) : ∏ x ∈ μ.cells, (μ.hookLength x : ℚ) =
    (∏ x ∈ (μ.erase c).cells, ((μ.erase c).hookLength x : ℚ)) * ∑ x ∈ μ.cells, prob μ c x := by
  obtain ⟨a, b⟩ := c
  have hm := mem_of_mem_corners hc
  have hsum : ∑ x ∈ μ.cells, prob μ (a, b) x = total (steps μ · b) a 0 * total (steps μ a) b 0 := by
    rw [← sum_weight _ a.lt_succ_self, ← sum_weight _ b.lt_succ_self, sum_mul_sum, ← sum_product']
    have h (x : ℕ × ℕ) : x ∈ Ico 0 a.succ ×ˢ Ico 0 b.succ ↔ x ≤ (a, b) := by simp [Prod.le_def, Nat.lt_succ_iff]
    exact (sum_subset (f := prob μ (a, b)) (fun x hx => mem_of_le ((h x).1 hx) hm)
      fun x _ hx => prob_of_not_le (mt (h x).2 hx)).symm
  have hline : {x ∈ (μ.erase (a, b)).cells | a = x.1 ∨ b = x.2} = Ico 0 a ×ˢ {b} ∪ {a} ×ˢ Ico 0 b := by
    ext ⟨i, j⟩
    have hrow : μ.rowLen a = b + 1 := (mem_corners_iff_rowLen.1 hc).1
    have hcol : μ.colLen b = a + 1 := colLen_of_mem_corners hc
    simp only [mem_filter, mem_cells, mem_erase hc, mem_union, mem_product, mem_singleton, mem_Ico, Ne, Prod.mk.injEq]
    rcases eq_or_ne i a with rfl | ha
    · rw [mem_iff_lt_rowLen]; omega
    · rcases eq_or_ne j b with rfl | hb <;> rw [mem_iff_lt_colLen] <;> omega
  have hprod : ∏ x ∈ (μ.erase (a, b)).cells with a = x.1 ∨ b = x.2, (1 + (steps μ x.1 x.2)⁻¹) =
      total (steps μ · b) a 0 * total (steps μ a) b 0 := by
    rw [hline, prod_union (disjoint_product.2 (.inl (by simp))), prod_product, prod_product]
    simp only [prod_singleton, total, ite_eq_left (Nat.zero_le _)]
  rw [hsum, ← hprod, prod_filter, ← prod_mul_distrib, ← mul_prod_erase μ.cells _ hm, (hookLength_eq_one_iff hm).2 hc,
    Nat.cast_one, one_mul, ← cells_erase hc]
  refine prod_congr rfl fun x hx => ?_
  have hpos : ((μ.erase (a, b)).hookLength x : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (hookLength_pos hx).ne'
  rw [steps, ← hookLength_erase hc (μ.erase_le _ hx)]
  split_ifs <;> simp [mul_add, hpos]

end HookWalk

open HookWalk in
/-- **The hook length formula.** -/
theorem numTableaux_mul_prod_hookLength (μ : YoungDiagram) : μ.numTableaux * ∏ x ∈ μ.cells, μ.hookLength x = μ.card ! := by
  induction hn : μ.card generalizing μ with
  | zero => simp [numTableaux_of_card_eq_zero hn, card_eq_zero.1 hn]
  | succ n ih =>
    have h (c) (hc : c ∈ μ.corners) :
        ((μ.erase c).numTableaux * ∏ x ∈ μ.cells, (μ.hookLength x : ℚ)) = n ! * ∑ x ∈ μ.cells, prob μ c x := by
      rw [prod_hookLength_eq hc, ← mul_assoc, ← ih (μ.erase c) (by have := card_erase_add_one hc; omega)]
      push_cast
      rfl
    rw [← Nat.cast_inj (R := ℚ), numTableaux_eq_sum_corners (by omega), Nat.factorial_succ]
    push_cast
    rw [sum_mul, sum_congr rfl h, ← mul_sum, sum_comm, sum_congr rfl fun x (hx : x ∈ μ.cells) => sum_prob hx, sum_const,
      show #μ.cells = n + 1 from hn]
    simp [mul_comm]

/-- The hook length formula, relative to the diagram without its first row. -/
theorem numTableaux_mul_prod_hookLength_row (μ : YoungDiagram) :
    μ.numTableaux * ∏ j ∈ range (μ.rowLen 0), (μ.rowLen 0 - j + μ.tail.colLen j) =
      μ.card.choose μ.tail.card * μ.tail.numTableaux * (μ.rowLen 0)! := by
  have hcol (j) : μ.tail.colLen j = μ.colLen j - 1 := eq_of_forall_lt_iff fun i => by
    rw [← mem_iff_lt_colLen, mem_tail, mem_iff_lt_colLen]; dsimp only; omega
  have hsplit : ∏ x ∈ μ.cells, μ.hookLength x =
      (∏ j ∈ range (μ.rowLen 0), (μ.rowLen 0 - j + μ.tail.colLen j)) * ∏ x ∈ μ.tail.cells, μ.tail.hookLength x := by
    rw [← prod_filter_mul_prod_filter_not _ (·.1 = 0)]
    congr 1
    · refine (prod_bij (fun j _ => (0, j)) (by simp [mem_iff_lt_rowLen]) (by simp) ?_ fun j hj => ?_).symm
      · rintro ⟨i, j⟩ h
        obtain ⟨hm, rfl : i = 0⟩ := mem_filter.1 h
        exact ⟨j, mem_range.2 (mem_iff_lt_rowLen.1 hm), rfl⟩
      · have hj := mem_range.1 hj
        have := hookLength_add (mem_iff_lt_rowLen.2 hj)
        have := mem_iff_lt_colLen.1 (mem_iff_lt_rowLen.2 hj)
        rw [hcol]; omega
    · refine (prod_bij (fun c _ => (c.1 + 1, c.2)) (by simp) (fun a _ b _ h => by simpa [Prod.ext_iff] using h) ?_ ?_).symm
      · rintro ⟨_ | i, j⟩ h
        · simp at h
        · exact ⟨(i, j), mem_tail.2 (mem_filter.1 h).1, rfl⟩
      · rintro ⟨i, j⟩ h
        have hm : (i + 1, j) ∈ μ := mem_tail.1 h
        have h₁ := hookLength_add (μ := μ.tail) h
        have := hookLength_add hm
        have := mem_iff_lt_colLen.1 hm
        rw [hcol, rowLen_tail] at h₁
        dsimp only; omega
  have h₁ := μ.numTableaux_mul_prod_hookLength
  have h₂ := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right μ.tail.card (μ.rowLen 0))
  rw [Nat.add_sub_cancel_left, card_tail_add_rowLen, ← h₁, hsplit, ← μ.tail.numTableaux_mul_prod_hookLength] at h₂
  refine Nat.eq_of_mul_eq_mul_right (prod_pos (s := μ.tail.cells) fun _ => hookLength_pos) ?_
  rw [mul_assoc, ← h₂]
  ring

end YoungDiagram
