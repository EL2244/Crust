import FregeModP.Counting.RobinsonSchensted.Words
/-!
# Growth diagrams

A growth diagram computes the Robinson–Schensted correspondence one cell of the board at a time. Each row and each
column carries a label across the board, and two labels may change where they cross. The rule for a crossing can be run
backwards, and it treats rows and columns alike.
-/
namespace FregeModP.RobinsonSchensted
open Finset
variable {m n i j i' j' a : ℕ}

/-! ## Induction and recursion over a grid -/

/-- Induction over the corners of the cells, from the top and left sides of the board. -/
theorem grid_induction (P : ℕ → ℕ → Prop) (top : ∀ j ≤ n, P 0 j) (left : ∀ i ≤ m, P i 0)
    (cell : ∀ i < m, ∀ j < n, P i j → P i (j + 1) → P (i + 1) j → P (i + 1) (j + 1)) (hi : i ≤ m) (hj : j ≤ n) :
    P i j := by
  induction i generalizing j with
  | zero => exact top j hj
  | succ i above =>
    induction j with
    | zero => exact left _ hi
    | succ j before => exact cell i hi j hj (above (by omega) (by omega)) (above (by omega) hj) (before (by omega))

/-- Induction over the corners of the cells, from the bottom and right sides of the board. -/
theorem grid_induction_back (P : ℕ → ℕ → Prop) (bottom : ∀ j ≤ n, P m j) (right : ∀ i ≤ m, P i n)
    (cell : ∀ i < m, ∀ j < n, P (i + 1) (j + 1) → P (i + 1) j → P i (j + 1) → P i j) (hi : i ≤ m) (hj : j ≤ n) :
    P i j := by
  rw [← Nat.sub_sub_self hi, ← Nat.sub_sub_self hj]
  refine grid_induction (fun i j => P (m - i) (n - j)) (fun j _ => bottom _ (n.sub_le j))
    (fun i _ => right _ (m.sub_le i)) (fun i hi j hj => ?_) (m.sub_le i) (n.sub_le j)
  rw [show m - i = m - (i + 1) + 1 by omega, show n - j = n - (j + 1) + 1 by omega]
  exact cell _ (by omega) _ (by omega)

/-- Start the columns and rows with the labels `x` and `y`, and let `f i j` update each label from itself and the
label that it crosses in the cell `(i, j)`. -/
theorem exists_labels (f : ℕ → ℕ → ℕ → ℕ → ℕ) (x y : ℕ → ℕ) : ∃ X Y : ℕ → ℕ → ℕ, X 0 = x ∧ Y 0 = y ∧
    (∀ i j, X (i + 1) j = f i j (X i j) (Y j i)) ∧ ∀ i j, Y (j + 1) i = f i j (Y j i) (X i j) := by
  let cross (i : ℕ) (x : ℕ → ℕ) (j : ℕ) : ℕ := Nat.rec (y i) (fun j label => f i j label (x j)) j
  let X (i : ℕ) : ℕ → ℕ := Nat.rec x (fun i x j => f i j (x j) (cross i x j)) i
  exact ⟨X, fun j i => cross i (X i) j, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-! ## Diagrams -/

/-- The labels `x` and `y` enter a cell and leave it as `x'` and `y'`. Different labels pass unchanged, and equal
labels both grow by one, except that two zeros have the choice. -/
def LocalRule (x y x' y' : ℕ) : Prop := (x = y ∧ x' = x + 1 ∧ y' = y + 1) ∨ ((x ≠ y ∨ x = 0) ∧ x' = x ∧ y' = y)

/-- A growth diagram on the `m` by `n` board. -/
structure Diagram (m n : ℕ) where
  /-- The label of column `j` after it has crossed `i` rows. -/
  column (i j : ℕ) : ℕ
  /-- The label of row `i` after it has crossed `j` columns. -/
  row (j i : ℕ) : ℕ
  rule {i j : ℕ} : i < m → j < n → LocalRule (column i j) (row j i) (column (i + 1) j) (row (j + 1) i)

namespace Diagram
variable (D : Diagram m n)

/-- Rows and columns change roles. -/
def transpose : Diagram n m where
  column := D.row
  row := D.column
  rule hj hi := by
    have := D.rule hi hj
    unfold LocalRule at *
    omega

/-- Two zeros grow in this cell. The marked cells will be those of the matching. -/
abbrev Marked (i j : ℕ) : Prop := D.column i j = 0 ∧ D.column (i + 1) j ≠ 0

/-- All labels start at zero. -/
def Blank : Prop := (∀ j < n, D.column 0 j = 0) ∧ ∀ i < m, D.row 0 i = 0

/-- How often the label `a` is met on a path from the top left of the board to the corner `(i, j)`. -/
def shape (i j a : ℕ) : ℕ := occurrences (D.row 0) i a + occurrences (D.column i) j a

theorem marked_transpose (hi : i < m) (hj : j < n) : D.transpose.Marked j i ↔ D.Marked i j := by
  have := D.rule hi hj
  simp only [Marked, transpose, LocalRule] at *
  omega

theorem shape_right (i j a : ℕ) : D.shape i (j + 1) a = D.shape i j a + if D.column i j = a then 1 else 0 := by
  simp only [shape, occurrences_succ, add_assoc]

/-- The count does not depend on the path, because both ways round a cell meet the same labels. -/
theorem shape_down (hi : i < m) (hj : j ≤ n) (a : ℕ) :
    D.shape (i + 1) j a = D.shape i j a + if D.row j i = a then 1 else 0 := by
  induction j with
  | zero => simp [shape, occurrences_succ]
  | succ j ih =>
    have := D.rule hi hj
    rw [shape_right, shape_right, ih (by omega)]
    grind [LocalRule]

theorem shape_transpose (hi : i ≤ m) (hj : j ≤ n) (a : ℕ) : D.transpose.shape j i a = D.shape i j a := by
  induction i with
  | zero => simp [shape, transpose]
  | succ i ih => rw [shape_right, D.shape_down hi hj, ih (by omega)]; rfl

/-! ## The minimum principle

For a label `a` other than zero, compare how often `a` and `a + 1` have been met. The difference takes its minimum on
the top and left sides of the board, and also on the bottom and right sides. This carries the property of being a
lattice word across the board, in either direction. -/

/-- By how much the label `a` is ahead of the next one. -/
def lead (i j a : ℕ) : ℤ := D.shape i j a - D.shape i j (a + 1)

/-- In one cell, neither the first corner nor the last is a strict minimum. -/
theorem lead_cell (ha : a ≠ 0) (hi : i < m) (hj : j < n) {c : ℤ} (right : c ≤ D.lead i (j + 1) a)
    (below : c ≤ D.lead (i + 1) j a) : c ≤ D.lead i j a ↔ c ≤ D.lead (i + 1) (j + 1) a := by
  have := D.rule hi hj
  simp only [lead, shape_right, D.shape_down hi hj.le, LocalRule] at *
  grind (splits := 40)

theorem le_lead_of_top_left (ha : a ≠ 0) {c : ℤ} (top : ∀ j ≤ n, c ≤ D.lead 0 j a) (left : ∀ i ≤ m, c ≤ D.lead i 0 a)
    (hi : i ≤ m) (hj : j ≤ n) : c ≤ D.lead i j a :=
  grid_induction (fun i j => c ≤ D.lead i j a) top left
    (fun _ hi _ hj first right below => (D.lead_cell ha hi hj right below).1 first) hi hj

theorem le_lead_of_bottom_right (ha : a ≠ 0) {c : ℤ} (bottom : ∀ j ≤ n, c ≤ D.lead m j a)
    (right : ∀ i ≤ m, c ≤ D.lead i n a) (hi : i ≤ m) (hj : j ≤ n) : c ≤ D.lead i j a :=
  grid_induction_back (fun i j => c ≤ D.lead i j a) bottom right
    (fun _ hi _ hj last below right => (D.lead_cell ha hi hj right below).2 last) hi hj

/-! ## Running the rule backwards -/

/-- Any two words are the final labels of some diagram. -/
theorem exists_of_final (m n : ℕ) (v w : ℕ → ℕ) :
    ∃ D : Diagram m n, (∀ i < m, D.row n i = v i) ∧ ∀ j < n, D.column m j = w j := by
  obtain ⟨X, Y, X₀, Y₀, stepX, stepY⟩ := exists_labels (fun _ _ x y => if x = y then x - 1 else x)
    (fun j => w (n - (j + 1))) fun i => v (m - (i + 1))
  refine ⟨⟨fun i j => X (m - i) (n - (j + 1)), fun j i => Y (n - j) (m - (i + 1)), fun {i j} hi hj => ?_⟩,
    fun i hi => ?_, fun j hj => ?_⟩
  · rw [show m - i = m - (i + 1) + 1 by omega, show n - j = n - (j + 1) + 1 by omega, stepX, stepY, LocalRule]
    split_ifs <;> omega
  · simpa only [Nat.sub_self, Y₀] using congrArg v (show m - (m - (i + 1) + 1) = i by omega)
  · simpa only [Nat.sub_self, X₀] using congrArg w (show n - (n - (j + 1) + 1) = j by omega)

/-- The final labels determine all the others. -/
theorem column_eq_of_final {D D' : Diagram m n} (rows : ∀ i < m, D.row n i = D'.row n i)
    (columns : ∀ j < n, D.column m j = D'.column m j) (hi : i ≤ m) (hj : j < n) : D.column i j = D'.column i j := by
  refine (grid_induction_back (fun i j => (j < n → D.column i j = D'.column i j) ∧ (i < m → D.row j i = D'.row j i))
    (fun j _ => ⟨columns j, by omega⟩) (fun i _ => ⟨by omega, rows i⟩)
    (fun i hi j hj _ below right => ?_) hi hj.le).1 hj
  have := D.rule hi hj
  have := D'.rule hi hj
  have := below.1 hj
  have := right.2 hi
  unfold LocalRule at *
  omega

/-- If no nonzero letter occurs more often than the next, then there is no largest nonzero letter, and hence none. -/
private theorem eq_zero_of_occurrences_le {w : ℕ → ℕ} (h : ∀ a ≠ 0, occurrences w n a ≤ occurrences w n (a + 1))
    (j : ℕ) (hj : j < n) : w j = 0 := by
  obtain ⟨k, hk, largest⟩ := exists_max_image (range n) w ⟨j, mem_range.2 hj⟩
  simp only [mem_range] at hk largest
  by_contra ne
  have none : occurrences w n (w k + 1) = 0 := occurrences_eq_zero.2 fun l hl => (Nat.lt_succ_of_le (largest l hl)).ne
  have := h (w k) (by have := largest j hj; omega)
  exact occurrences_eq_zero.1 (by omega : occurrences w n (w k) = 0) k hk rfl

/-- **If the final labels are lattice words with the same nonzero letters, then all labels started at zero.** -/
theorem blank_of_final (rows : IsLatticeWord m (D.row n)) (columns : IsLatticeWord n (D.column m))
    (same : ∀ a ≠ 0, occurrences (D.row n) m a = occurrences (D.column m) n a) : D.Blank := by
  have same_start (a) (ha : a ≠ 0) : occurrences (D.column 0) n a = occurrences (D.row 0) m a := by
    simpa [shape, transpose, same a ha] using D.shape_transpose le_rfl le_rfl a
  -- On the bottom and right sides, the lead is smallest at the two far corners. Compare these with the top left.
  have behind (a) (ha : a ≠ 0) : occurrences (D.row 0) m a ≤ occurrences (D.row 0) m (a + 1) := by
    have bottom (j) (hj : j ≤ n) : D.lead m 0 a ≤ D.lead m j a := by
      have := columns j hj a
      simp only [lead, shape, occurrences_zero]
      omega
    have right (i) (hi : i ≤ m) : D.lead m 0 a ≤ D.lead i n a := by
      have := rows i hi a
      rw [lead, lead, ← D.shape_transpose hi le_rfl, ← D.shape_transpose hi le_rfl]
      simp only [shape, transpose, occurrences_zero, same_start a ha, same_start (a + 1) a.succ_ne_zero]
      omega
    simpa [lead, shape] using D.le_lead_of_bottom_right ha bottom right m.zero_le n.zero_le
  refine ⟨eq_zero_of_occurrences_le fun a ha => ?_, eq_zero_of_occurrences_le behind⟩
  rw [same_start a ha, same_start (a + 1) a.succ_ne_zero]
  exact behind a ha

/-! ## The label 1 -/

/-- The count of the label 1 obeys the recursion for the longest increasing subsequence. -/
theorem shape_one (hi : i < m) (hj : j < n) : D.shape (i + 1) (j + 1) 1 =
    if D.Marked i j then D.shape i j 1 + 1 else max (D.shape i (j + 1) 1) (D.shape (i + 1) j 1) := by
  have := D.rule hi hj
  simp only [shape_right, D.shape_down hi hj.le, LocalRule, Marked] at *
  grind (splits := 40)

theorem shape_mono (hii : i ≤ i') (hjj : j ≤ j') (hi : i' ≤ m) (hj : j' ≤ n) : D.shape i j a ≤ D.shape i' j' a :=
  calc D.shape i j a ≤ D.shape i j' a := Nat.add_le_add_left (occurrences_mono hjj) _
    _ = D.transpose.shape j' i a := (D.shape_transpose (hii.trans hi) hj a).symm
    _ ≤ D.transpose.shape j' i' a := Nat.add_le_add_left (occurrences_mono hii) _
    _ = D.shape i' j' a := D.shape_transpose hi hj a

theorem shape_one_lt (marked : D.Marked i j) (hii : i < i') (hjj : j < j') (hi : i' ≤ m) (hj : j' ≤ n) :
    D.shape i j 1 < D.shape i' j' 1 := by
  have := D.shape_mono (a := 1) (Nat.succ_le_of_lt hii) (Nat.succ_le_of_lt hjj) hi hj
  rwa [D.shape_one (by omega) (by omega), ite_eq_left marked] at this

/-! ## Running the rule forwards from zero -/

namespace Blank
variable {D} {D' : Diagram m n} (blank : D.Blank)
include blank

theorem transpose : D.transpose.Blank := ⟨blank.2, blank.1⟩

theorem shape_eq (hi : i ≤ m) (ha : a ≠ 0) : D.shape i j a = occurrences (D.column i) j a := by
  rw [shape, occurrences_eq_zero.2 fun k hk => by rw [blank.2 k (by omega)]; exact ha.symm, zero_add]

theorem shape_top (hj : j ≤ n) (ha : a ≠ 0) : D.shape 0 j a = 0 := by
  rw [← D.shape_transpose m.zero_le hj, blank.transpose.shape_eq hj ha, occurrences_zero]

/-- A column keeps the label zero until it meets a marked cell. -/
theorem column_eq_zero (hi : i ≤ m) (hj : j < n) : D.column i j = 0 ↔ ∀ k < i, ¬D.Marked k j := by
  induction i with
  | zero => simp [blank.1 j hj]
  | succ i ih =>
    have := D.rule hi hj
    rw [Nat.forall_lt_succ_right, ← ih (by omega)]
    unfold LocalRule Marked at *
    omega

theorem row_eq_zero (hi : i < m) (hj : j ≤ n) : D.row j i = 0 ↔ ∀ k < j, ¬D.Marked i k :=
  (blank.transpose.column_eq_zero hj hi).trans
    (forall₂_congr fun _ hk => not_congr (D.marked_transpose hi (hk.trans_le hj)))

/-- The marked cells determine the final labels. -/
theorem final_eq (blank' : D'.Blank) (same : ∀ i < m, ∀ j < n, D.Marked i j ↔ D'.Marked i j) :
    (∀ i < m, D.row n i = D'.row n i) ∧ ∀ j < n, D.column m j = D'.column m j := by
  refine grid_induction (fun i j => (∀ k < i, D.row j k = D'.row j k) ∧ ∀ k < j, D.column i k = D'.column i k)
    (fun j hj => ⟨by omega, fun k hk => ?_⟩) (fun i hi => ⟨fun k hk => ?_, by omega⟩)
    (fun i hi j hj _ right below => ?_) le_rfl le_rfl
  · rw [blank.1 k (by omega), blank'.1 k (by omega)]
  · rw [blank.2 k (by omega), blank'.2 k (by omega)]
  · have step : D.row (j + 1) i = D'.row (j + 1) i ∧ D.column (i + 1) j = D'.column (i + 1) j := by
      have rule := D.rule hi hj
      have rule' := D'.rule hi hj
      have marks := same i hi j hj
      simp only [LocalRule, Marked, right.2 j j.lt_succ_self, below.1 i i.lt_succ_self] at rule rule' marks
      omega
    exact ⟨Nat.forall_lt_succ_right.2 ⟨right.1, step.1⟩, Nat.forall_lt_succ_right.2 ⟨below.2, step.2⟩⟩

/-- **The final labels of the columns are a lattice word if and only if there are enough zeros** before each marked
cell. The condition on the other letters always holds, by the minimum principle. -/
theorem isLatticeWord_column : IsLatticeWord n (D.column m) ↔
    ∀ i < m, ∀ j < n, D.Marked i j → D.shape i j 1 < occurrences (D.column m) j 0 := by
  constructor
  · intro lattice i hi j hj marked
    have matched : D.column m j ≠ 0 := fun zero => (blank.column_eq_zero le_rfl hj).1 zero i hi marked
    calc D.shape i j 1 < D.shape m (j + 1) 1 := D.shape_one_lt marked hi j.lt_succ_self le_rfl hj
      _ = occurrences (D.column m) (j + 1) 1 := blank.shape_eq le_rfl one_ne_zero
      _ ≤ occurrences (D.column m) (j + 1) 0 := lattice (j + 1) hj 0
      _ = occurrences (D.column m) j 0 := by rw [occurrences_succ, ite_eq_right matched, add_zero]
  · intro enough j hj a
    obtain rfl | ha := eq_or_ne a 0
    · rw [zero_add, ← blank.shape_eq le_rfl one_ne_zero]
      refine grid_induction (fun i j => D.shape i j 1 ≤ occurrences (D.column m) j 0)
        (fun j hj => by simp [blank.shape_top hj]) (fun i hi => by simp [blank.shape_eq hi])
        (fun i hi j hj _ right below => ?_) le_rfl hj
      have more := occurrences_mono (w := D.column m) (a := 0) (Nat.le_add_right j 1)
      rw [D.shape_one hi hj]
      split_ifs with marked
      exacts [(enough i hi j hj marked).trans_le more, max_le right (below.trans more)]
    · have := D.le_lead_of_top_left (c := 0) ha (fun j hj => by simp [lead, blank.shape_top hj, ha])
        (fun i hi => by simp [lead, blank.shape_eq hi, ha]) le_rfl hj
      simpa [lead, blank.shape_eq le_rfl, ha] using this

theorem isLatticeWord_row : IsLatticeWord m (D.row n) ↔
    ∀ i < m, ∀ j < n, D.Marked i j → D.shape i j 1 < occurrences (D.row n) i 0 := by
  refine blank.transpose.isLatticeWord_column.trans ⟨fun h i hi j hj => ?_, fun h j hj i hi => ?_⟩
  · rw [← D.marked_transpose hi hj, ← D.shape_transpose hi.le hj.le]
    exact h j hj i hi
  · rw [D.marked_transpose hi hj, D.shape_transpose hi.le hj.le]
    exact h i hi j hj

end Blank
end Diagram
end FregeModP.RobinsonSchensted
