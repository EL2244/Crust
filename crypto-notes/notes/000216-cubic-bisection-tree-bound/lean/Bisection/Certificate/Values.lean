import Bisection.Certificate.Entries
import Bisection.Certificate.Tables
import Bisection.Certificate.WeightBounds
import Bisection.Rule.GridSums

/-! # What the tables and the stored weights stand for -/

noncomputable section

namespace Bisection.Certificate

/-! ## The weights -/

theorem isWeight_toWeight {n : ℕ} {w : ℝ} (h : n ≤ 2 ^ 60 * w) : IsWeight (toWeight n) w := by
  have rounded := Nat.cast_le (α := ℝ).2 (show toWeight n * 2 ^ 20 ≤ n by rw [toWeight]; omega)
  push_cast at rounded
  exact ⟨Nat.mod_lt _ (by decide), by linarith⟩

theorem getD_map_range {α : Type} (f : ℕ → α) (n k : ℕ) (default : α) :
    ((List.range n).map f)[k]?.getD default = if k < n then f k else default := by
  by_cases h : k < n <;> simp [h]

private theorem isWeight_getD {f : ℕ → ℕ} {n k : ℕ} {w : ℝ} (h : f k ≤ 2 ^ 60 * w) :
    IsWeight (((List.range n).map fun k => toWeight (f k))[k]?.getD 0) w := by
  rw [getD_map_range]
  split
  exacts [isWeight_toWeight h, .zero (isWeight_toWeight h).nonneg]

theorem areWeights_sumWeights {i : ℕ} {x : ℤ} (hx : x = i - 176) :
    AreWeights (nth sumWeights i []) (noise x) (lastSum x) := by
  rw [nth_eq, sumWeights_eq, computeSumWeights, getD_map_range, ← hx]
  split
  · exact ⟨by simp, fun k => isWeight_getD (by exact noiseBelow_le _ _)⟩
  · exact ⟨by simp, fun k => .zero (noise_nonneg _ _)⟩

theorem areWeights_valueWeights {i : ℕ} {z : ℤ} (hz : z = i - 264) :
    AreWeights (nth valueWeights i []) (noise · z) (lastValue z) := by
  rw [nth_eq, valueWeights_eq, computeValueWeights, getD_map_range, ← hz]
  split
  · exact ⟨by simp, fun k => isWeight_getD (by exact noiseBelow_le _ _)⟩
  · exact ⟨by simp, fun k => .zero (noise_nonneg _ _)⟩

theorem isWeight_labelWeight (l : Label) (i : ℕ) : IsWeight (labelWeight l i) (chance l (i - 448)) := by
  have index (f : Label → List ℕ) : (labels.map f)[labels.idxOf l]?.getD [] = f l := by cases l <;> rfl
  rw [labelWeight, nth_eq, nth_eq, labelWeights_eq, computeLabelWeights, index]
  exact isWeight_getD (f := fun i => chanceBelow l (i - 448)) (chanceBelow_le _ _)

/-! ## The tables -/

namespace Table

/-- The function that a table stands for. -/
def value (A : Table) : Grid := fun x z =>
  if x ≤ 176 ∧ -448 ≤ x + z then digit (A.rows.row (448 + x + z).toNat) (176 - x).toNat / 2 ^ 40 else 0

theorem small (A : Table) : A.rows.Small := fun i => by
  obtain ⟨n, h⟩ := A.trimmed i
  rw [h, Nat.land_eq]
  exact small_and_entryMask n

theorem short (A : Table) (i : ℕ) : Short 352 (A.rows.row i) := by
  obtain ⟨n, h⟩ := A.trimmed i
  rw [h, Nat.land_eq]
  exact short_and_entryMask (width := 352) (blocks := 1) n

theorem digit_of (f : ℕ → ℕ) (i j : ℕ) :
    digit ((of f).rows.row i) j = if j < 352 then digit (f i) j % 2 ^ 34 else 0 :=
  digit_and_entryMask (width := 352) (blocks := 1) (f i) j

theorem value_eq (A : Table) {x z : ℤ} {i j : ℕ} (hi : i = 448 + x + z) (hj : j = 176 - x) :
    A.value x z = entry (A.rows.row i) j := by
  rw [value, ite_eq_left (by omega), ← hi, ← hj, Int.toNat_natCast, Int.toNat_natCast, entry]

theorem value_nonneg (A : Table) (x z : ℤ) : 0 ≤ A.value x z := by
  rw [value]
  split
  exacts [entry_nonneg _ _, le_rfl]

theorem value_eq_zero (A : Table) {x z : ℤ} (outside : ¬(-176 < x ∧ x ≤ 176 ∧ -448 ≤ x + z)) : A.value x z = 0 := by
  rw [value]
  split
  exacts [entry_eq_zero (A.short _ _ (by omega)), rfl]

/-- A point has the same place in all tables, or it has none. -/
theorem place (x z : ℤ) : (∀ A : Table, A.value x z = 0) ∨
    ∃ i, ∃ j < 352, ∀ A : Table, A.value x z = entry (A.rows.row i) j := by
  by_cases inside : -176 < x ∧ x ≤ 176 ∧ -448 ≤ x + z
  · exact .inr ⟨(448 + x + z).toNat, (176 - x).toNat, by omega, fun A => A.value_eq (by omega) (by omega)⟩
  · exact .inl fun A => A.value_eq_zero inside

theorem value_zero (x z : ℤ) : Table.zero.value x z = 0 := by
  obtain h | ⟨i, j, -, h⟩ := place x z <;> rw [h]
  exact entry_eq_zero (by simp [zero, digit_of])

theorem sum_digit_le (tables : List Table) (i j : ℕ) :
    (tables.map fun A => digit (A.rows.row i) j).sum ≤ tables.length * 2 ^ 34 :=
  Complexity.sum_map_le_length_mul fun A _ => (A.small i j).le

theorem sum_entry (tables : List Table) (i j : ℕ) :
    (tables.map fun A => entry (A.rows.row i) j).sum = (tables.map fun A => digit (A.rows.row i) j).sum / 2 ^ 40 := by
  simp only [entry, Nat.cast_list_sum, List.map_map, div_eq_mul_inv, ← List.sum_map_mul_right, Function.comp_def]

theorem digit_sum {tables : List Table} (few : tables.length ≤ 1000) (i : ℕ) {j : ℕ} (hj : j < 352) :
    digit ((sum tables).rows.row i) j = (tables.map fun A => digit (A.rows.row i) j).sum % 2 ^ 34 := by
  rw [sum, digit_of, ite_eq_left hj, sumOver_eq, Spells.list_sum (fun A : Table => spells_digit (A.rows.row i)) tables
    fun j => (sum_digit_le tables i j).trans_lt (by omega)]

theorem value_sum_le {tables : List Table} (few : tables.length ≤ 1000) (x z : ℤ) :
    (Table.sum tables).value x z ≤ (tables.map (·.value x z)).sum := by
  obtain h | ⟨i, j, hj, h⟩ := place x z
  · simp [h]
  simp only [h, sum_entry]
  rw [entry, digit_sum few i hj]
  exact div_le_div_of_nonneg_right (Nat.cast_le.2 (Nat.mod_le _ _)) (by norm_num)

theorem value_monus (A B : Table) (x z : ℤ) : (A.monus B).value x z = max (A.value x z - B.value x z) 0 := by
  obtain h | ⟨i, j, hj, h⟩ := place x z
  · simp [h]
  have fits (A : Table) (j : ℕ) : digit (A.rows.row i) j < 2 ^ 83 := (A.small i j).trans (by decide)
  simp only [h, entry]
  rw [monus, digit_of, ite_eq_left hj, guards, digit_monus (fits A) (fits B) (B.short i) hj,
    Nat.mod_eq_of_lt ((Nat.sub_le _ _).trans_lt (A.small i j))]
  obtain le | le := Nat.le_total (digit (A.rows.row i) j) (digit (B.rows.row i) j)
  · rw [Nat.sub_eq_zero_of_le le, Nat.cast_zero, zero_div]
    exact (max_eq_right (sub_nonpos.2 (entry_le_entry le))).symm
  · rw [Nat.cast_sub le, sub_div]
    exact (max_eq_left (sub_nonneg.2 (entry_le_entry le))).symm

theorem value_const (f : ℤ → ℕ) {x z : ℤ} (inside : -176 < x ∧ x ≤ 176 ∧ -448 ≤ x + z) :
    (Table.const f).value x z = (f x % 2 ^ 34 : ℕ) / 2 ^ 40 := by
  rw [value, ite_eq_left inside.2, const, digit_of, ite_eq_left (by omega), digit_pattern fun _ => Nat.mod_lt _ (by decide),
    ite_eq_left (by omega), show 176 - (((176 - x).toNat % 352 : ℕ) : ℤ) = x by omega, Nat.mod_mod_of_dvd _ (by decide)]

theorem digit_ofList_le (S : ℕ) (rows : List ℕ) (i j : ℕ) :
    digit ((ofList S rows).rows.row i) j ≤
      if 448 - S ≤ i ∧ i < 448 + S then digit (rows[i - (448 - S)]?.getD 0) j else 0 := by
  simp only [ofList, digit_of, force_eq, nth_eq, Bool.cond_eq_ite, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]
  have := zero_digit j
  split_ifs <;> omega

theorem value_ofList_toList_le (S : ℕ) (A : Table) (x z : ℤ) :
    (Table.ofList S (A.toList S)).value x z ≤ A.value x z := by
  obtain h | ⟨i, j, -, h⟩ := place x z <;> rw [h, h]
  refine entry_le_entry ((digit_ofList_le _ _ _ _).trans ?_)
  rw [toList, getD_map_range]
  split_ifs with inside
  · rw [force_eq, Nat.add_sub_cancel' inside.1]
  all_goals simp

theorem value_ofList_nth_le (S : ℕ) (tables : List Table) (n : ℕ) (x z : ℤ) :
    (Table.ofList S (nth (tables.map (·.toList S)) n [])).value x z ≤ (nth tables n .zero).value x z := by
  simp only [nth_eq, List.getElem?_map]
  cases tables[n]?
  · simp [ofList, zero]
  · exact value_ofList_toList_le ..

end Table

theorem densityTable_le (x z : ℤ) : densityTable.value x z ≤ density x := by
  have below := densityBelow_le x
  by_cases inside : -176 < x ∧ x ≤ 176 ∧ -448 ≤ x + z
  · rw [densityTable, Table.value_const _ inside]
    generalize densityBelow x = n at below
    have rounded := Nat.cast_le (α := ℝ).2 (show n / 2 ^ 20 % 2 ^ 34 * 2 ^ 20 ≤ n by omega)
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at rounded
    linarith
  · rw [Table.value_eq_zero _ inside]
    linarith [(densityBelow x).cast_nonneg (α := ℝ)]

end Bisection.Certificate
