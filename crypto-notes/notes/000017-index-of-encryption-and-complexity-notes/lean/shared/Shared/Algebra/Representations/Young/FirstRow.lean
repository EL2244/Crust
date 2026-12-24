import Shared.Algebra.Representations.Young.Tableaux

/-! # Tableaux whose first entries lie in the first row

These are the standard tableaux of the skew shape `μ / (m)`. Such a tableau is given by the set of its entries below the
first row and by their relative order. -/

noncomputable section

open Finset

namespace StandardTableau

open YoungDiagram

variable {n m : ℕ} {μ : YoungDiagram}

/-- The entries below `m` lie in the first row. -/
def StartsInRow (T : StandardTableau n) (m : ℕ) : Prop := ∀ i : Fin n, i.val < m → T.cell i = (0, i.val)

instance (T : StandardTableau n) : Decidable (T.StartsInRow m) := inferInstanceAs (Decidable (∀ _, _))

theorem startsInRow_iff_content {T : StandardTableau n} : T.StartsInRow m ↔ ∀ i : Fin n, i.val < m → T.content i = i := by
  refine ⟨fun h i hi => by simp [content_eq, h i hi], fun h i hi => ?_⟩
  have hc := h i hi
  rw [content_eq] at hc
  obtain ⟨j, hj, he⟩ := T.exists_le i (0, i) ⟨Nat.zero_le _, by dsimp only; omega⟩
  have hc := h j (by omega)
  rw [content_eq, he] at hc
  obtain rfl : j = i := by dsimp only at hc; omega
  exact he

/-- The tableau that has the entries `0, …, l` in its first row and all others in its first column. -/
def hook (n l : ℕ) : StandardTableau n where
  cell i := if i ≤ l then (0, i) else (i - l, 0)
  injective i j h := by
    dsimp only at h
    split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega
  exists_le i := by
    rintro ⟨a, b⟩ hle
    have h : a = 0 ∧ b ≤ i ∧ b ≤ l ∨ a ≠ 0 ∧ b = 0 ∧ a + l ≤ i := by
      split_ifs at hle <;> simp only [Prod.mk_le_mk] at hle <;> omega
    obtain ⟨rfl, h, h'⟩ | ⟨h', rfl, h⟩ := h
    · exact ⟨⟨b, by omega⟩, h, ite_eq_left h'⟩
    · exact ⟨⟨a + l, by omega⟩, h, by simp [h']⟩

/-- Every diagram can be filled by its first row, then its first column, and then the rest. -/
theorem exists_hook (hμ : μ.card = n) : ∃ T : StandardTableau n, T.shape = μ ∧ T.StartsInRow (μ.rowLen 0) ∧
    ∀ i : Fin n, μ.rowLen 0 ≤ i → i + 1 < μ.rowLen 0 + μ.colLen 0 → T.cell i = (i + 1 - μ.rowLen 0, 0) := by
  have h0 : 0 < μ.rowLen 0 ↔ 0 < μ.colLen 0 := mem_iff_lt_rowLen.symm.trans mem_iff_lt_colLen
  have hle : (hook (μ.rowLen 0 + μ.colLen 0 - 1) (μ.rowLen 0 - 1)).shape ≤ μ := le_def.2 fun c hc => by
    obtain ⟨i, rfl⟩ := mem_shape.1 hc
    dsimp only [hook]
    split_ifs
    · exact mem_iff_lt_rowLen.2 (by omega)
    · exact mem_iff_lt_colLen.2 (by omega)
  obtain ⟨T, hT, h⟩ := exists_extension _ hle hμ (by simpa only [card_shape, hμ] using YoungDiagram.card_le_card hle)
  refine ⟨T, hT, fun i hi => (h ⟨i, by omega⟩).trans (ite_eq_left ?_), fun i hi hi' => (h ⟨i, by omega⟩).trans ?_⟩
  · dsimp only; omega
  · exact (ite_eq_right (by dsimp only; omega)).trans (Prod.ext (by dsimp only; omega) rfl)

end StandardTableau

namespace YoungDiagram

open StandardTableau

variable {n m t : ℕ} {μ : YoungDiagram}

/-- For `m ≤ μ.card`, the number of standard tableaux of the skew shape `μ / (m)`. -/
def numSkewTableaux (μ : YoungDiagram) (m : ℕ) : ℕ := #{T : StandardTableau μ.card | T.shape = μ ∧ T.StartsInRow m}

theorem numSkewTableaux_eq_card (h : μ.card = n) :
    μ.numSkewTableaux m = #{T : StandardTableau n | T.shape = μ ∧ T.StartsInRow m} := by
  subst h; rfl

@[simp] theorem numSkewTableaux_zero : μ.numSkewTableaux 0 = μ.numTableaux := by
  rw [← card_filter_shape rfl, numSkewTableaux]
  exact congrArg _ (filter_congr fun T _ => by simp [StartsInRow])

theorem numSkewTableaux_pos_iff (hm : m ≤ μ.card) : 0 < μ.numSkewTableaux m ↔ m ≤ μ.rowLen 0 := by
  refine card_pos.trans ⟨fun ⟨T, hT⟩ => le_of_forall_lt fun i hi => ?_, fun h => ?_⟩
  · obtain ⟨hT, hrow⟩ := (mem_filter.1 hT).2
    have := T.cell_mem_shape ⟨i, hi.trans_le hm⟩
    rwa [hrow _ hi, hT, mem_iff_lt_rowLen] at this
  · obtain ⟨T, hT, hrow, -⟩ := exists_hook (μ := μ) rfl
    exact ⟨T, mem_filter.2 ⟨mem_univ _, hT, fun i hi => hrow i (hi.trans_le h)⟩⟩

theorem numSkewTableaux_eq_sum_corners (hm : m < μ.card) :
    μ.numSkewTableaux m = ∑ c ∈ μ.corners, (μ.erase c).numSkewTableaux m := by
  obtain ⟨n, hn⟩ : ∃ n, μ.card = n + 1 := ⟨μ.card - 1, by omega⟩
  have h (T : StandardTableau (n + 1)) : T.StartsInRow m ↔ T.init.StartsInRow m :=
    ⟨fun h i => h i.castSucc, fun h i hi => h ⟨i, by omega⟩ hi⟩
  rw [numSkewTableaux_eq_card hn, ← filter_filter, card_filter]
  simp only [h]
  rw [sum_shape_succ μ fun _ S => if S.StartsInRow m then 1 else 0]
  refine sum_congr rfl fun c hc => ?_
  rw [← card_filter, filter_filter, numSkewTableaux_eq_card (n := n) (by have := card_erase_add_one hc; omega)]

/-- The corners of a diagram are those of its tail and, if the first row is longer than the second, the end of that row. -/
theorem sum_corners_tail_erase (μ : YoungDiagram) (f : YoungDiagram → ℕ) : ∑ c ∈ μ.corners, f (μ.erase c).tail =
    (if μ.rowLen 1 < μ.rowLen 0 then f μ.tail else 0) + ∑ c ∈ μ.tail.corners, f (μ.tail.erase c) := by
  have hc (c : ℕ × ℕ) : c ∈ μ.tail.corners ↔ (c.1 + 1, c.2) ∈ μ.corners := by simp [mem_corners]
  rw [← sum_filter_add_sum_filter_not _ (·.1 = 0)]
  congr 1
  · have h (c : ℕ × ℕ) : c ∈ {c ∈ μ.corners | c.1 = 0} ↔ μ.rowLen 1 < μ.rowLen 0 ∧ c = (0, μ.rowLen 0 - 1) := by
      obtain ⟨_ | a, b⟩ := c <;> simp [mem_corners_iff_rowLen]
      omega
    split_ifs with hlt
    · have hmem := (h _).2 ⟨hlt, rfl⟩
      rw [sum_eq_single_of_mem _ hmem fun c hc hne => absurd ((h c).1 hc).2 hne]
      exact congrArg f (ext_mem fun d => by simp [mem_erase (mem_filter.1 hmem).1])
    · exact sum_eq_zero fun c hc => absurd ((h c).1 hc).1 hlt
  · refine (sum_bij (fun c _ => (c.1 + 1, c.2)) (fun c h => ?_) (fun a _ b _ h => ?_) ?_ fun c h => ?_).symm
    · exact mem_filter.2 ⟨(hc c).1 h, Nat.succ_ne_zero _⟩
    · simpa [Prod.ext_iff] using h
    · rintro ⟨_ | a, b⟩ h
      · simp at h
      · exact ⟨(a, b), (hc _).2 (mem_filter.1 h).1, rfl⟩
    · exact congrArg f (ext_mem fun d => by simp [mem_erase h, mem_erase ((hc c).1 h), Prod.ext_iff])

theorem numSkewTableaux_le_and_eq (hμ : μ.card = m + t) :
    μ.numSkewTableaux m ≤ t.choose μ.tail.card * μ.tail.numTableaux ∧
      (μ.rowLen 1 ≤ m → μ.numSkewTableaux m = t.choose μ.tail.card * μ.tail.numTableaux) := by
  induction t generalizing μ with
  | zero =>
    have hcard := μ.card_tail_add_rowLen
    have hpos := numSkewTableaux_pos_iff hμ.ge
    have hle : μ.numSkewTableaux m ≤ 1 := card_le_one.2 fun S hS T hT => StandardTableau.ext <| funext fun i =>
      ((mem_filter.1 hS).2.2 i (by omega)).trans ((mem_filter.1 hT).2.2 i (by omega)).symm
    rw [add_zero] at hpos
    rcases hk : μ.tail.card with _ | k
    · rw [numTableaux_of_card_eq_zero hk, Nat.choose_self]; omega
    · rw [Nat.choose_zero_succ, zero_mul]; omega
  | succ t ih =>
    have ih (c) (hc : c ∈ μ.corners) := ih (μ := μ.erase c) (by have := card_erase_add_one hc; omega)
    have hsum := μ.sum_corners_tail_erase fun ν => t.choose ν.card * ν.numTableaux
    have hpascal : (t + 1).choose μ.tail.card * μ.tail.numTableaux = t.choose μ.tail.card * μ.tail.numTableaux +
        ∑ c ∈ μ.tail.corners, t.choose (μ.tail.erase c).card * (μ.tail.erase c).numTableaux := by
      rcases hk : μ.tail.card with _ | k
      · rw [sum_eq_zero fun c hc => absurd (mem_of_mem_corners hc) (notMem_of_card_eq_zero hk)]
        simp
      · rw [Nat.choose_succ_succ', add_mul, add_comm, add_right_inj, numTableaux_eq_sum_corners (by omega), mul_sum]
        exact sum_congr rfl fun c hc => by rw [Nat.succ_injective ((card_erase_add_one hc).trans hk)]
    rw [numSkewTableaux_eq_sum_corners (by omega), hpascal]
    refine ⟨(sum_le_sum fun c hc => (ih c hc).1).trans ?_, fun h => (sum_congr rfl fun c hc => (ih c hc).2 ?_).trans ?_⟩
    · rw [hsum]; split_ifs <;> omega
    · exact le_of_forall_lt fun j hj => (mem_iff_lt_rowLen.1 (μ.erase_le c (mem_iff_lt_rowLen.2 hj))).trans_le h
    · rw [hsum]
      split_ifs with hlt
      · rfl
      · rw [Nat.choose_eq_zero_of_lt (by have := μ.card_tail_add_rowLen; omega), zero_mul]

/-- If the second row ends within the first `m` columns, the entries below the first row can be chosen freely. -/
theorem numSkewTableaux_eq (hμ : μ.card = m + t) (h : μ.rowLen 1 ≤ m) :
    μ.numSkewTableaux m = t.choose μ.tail.card * μ.tail.numTableaux := (numSkewTableaux_le_and_eq hμ).2 h

theorem numTableaux_le_choose_mul (μ : YoungDiagram) :
    μ.numTableaux ≤ μ.card.choose μ.tail.card * μ.tail.numTableaux := by
  simpa using (numSkewTableaux_le_and_eq (zero_add μ.card).symm).1

end YoungDiagram
