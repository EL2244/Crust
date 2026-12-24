import Bisection.Certificate.Moves
import Shared.Complexity.Math.ListSum

/-! # Digits as real numbers

A weighted sum of rows, rounded down, is at most the same sum in real numbers. -/

noncomputable section

open Finset

namespace Bisection.Certificate

variable {width blocks : ℕ}

/-- The real number that the digit `j` of `n` stands for. -/
def entry (n j : ℕ) : ℝ := digit n j / 2 ^ 40

theorem entry_nonneg (n j : ℕ) : 0 ≤ entry n j := div_nonneg (Nat.cast_nonneg _) (by norm_num)

theorem entry_eq_zero {n j : ℕ} (h : digit n j = 0) : entry n j = 0 := by simp [entry, h]

theorem entry_le_entry {n j n' j' : ℕ} (h : digit n j ≤ digit n' j') : entry n j ≤ entry n' j' :=
  div_le_div_of_nonneg_right (Nat.cast_le.2 h) (by norm_num)

theorem entry_roundDown_le (n j : ℕ) : entry (roundDown (entryMask width blocks) n) j ≤ digit n j / 2 ^ 80 := by
  have rounded := Nat.cast_le (α := ℝ).2 (digit_roundDown_le (width := width) (blocks := blocks) n j)
  push_cast at rounded
  rw [entry]
  linarith

/-- The product of two rows is their convolution. -/
theorem digit_mul {a b L : ℕ} (short : Short L a) (hL : L ≤ 352) (ha : Small a) (hb : Small b) (j : ℕ) :
    digit (a * b) j < 2 ^ 77 ∧
      (digit (a * b) j / 2 ^ 80 : ℝ) = ∑ k ∈ range L, if k ≤ j then entry a k * entry b (j - k) else 0 := by
  have bound (j : ℕ) : ∑ k ∈ range L, digit a k * digit (b <<< (84 * k)) j < 2 ^ 77 :=
    (ha.convolution_le hb L j).trans_lt (by omega)
  rw [short.spells_mul b fun j => (bound j).trans (by decide)]
  refine ⟨bound j, ?_⟩
  rw [Nat.cast_sum, sum_div]
  refine sum_congr rfl fun k _ => ?_
  rw [digit_shiftLeft]
  split
  · rw [entry, entry, Nat.cast_mul]
    ring
  · simp

/-- The number `n` has 40 bits and stands for at most `w`. -/
structure IsWeight (n : ℕ) (w : ℝ) : Prop where
  lt : n < 2 ^ 40
  le : n / 2 ^ 40 ≤ w

theorem IsWeight.zero {w : ℝ} (h : 0 ≤ w) : IsWeight 0 w := ⟨by decide, by simpa using h⟩

theorem IsWeight.nonneg {n : ℕ} {w : ℝ} (h : IsWeight n w) : 0 ≤ w :=
  le_trans (div_nonneg (Nat.cast_nonneg _) (by norm_num)) h.le

theorem IsWeight.mul_digit_le {n : ℕ} {w : ℝ} (h : IsWeight n w) (a j : ℕ) :
    ((n * digit a j : ℕ) / 2 ^ 80 : ℝ) ≤ w * entry a j :=
  le_trans (le_of_eq (by rw [entry, Nat.cast_mul]; ring)) (mul_le_mul_of_nonneg_right h.le (entry_nonneg a j))

/-- Up to 1000 rows can be weighted and added before a digit overflows. -/
theorem entry_combination_le {α : Type} {l : List α} {n a : α → ℕ} {w : α → ℝ} (few : l.length ≤ 1000)
    (weight : ∀ i, IsWeight (n i) (w i)) (small : ∀ i, Small (a i)) (j : ℕ) :
    entry (roundDown (entryMask width blocks) (l.map fun i => n i * a i).sum) j ≤
      (l.map fun i => w i * entry (a i) j).sum := by
  refine (entry_roundDown_le _ _).trans ?_
  rw [Spells.list_sum (fun i => (spells_digit (a i)).const_mul (n i)) l fun j => ?_]
  · simp only [Nat.cast_list_sum, List.map_map, div_eq_mul_inv, ← List.sum_map_mul_right]
    exact List.sum_le_sum fun i _ => (weight i).mul_digit_le _ _
  · refine (Complexity.sum_map_le_length_mul fun i _ => Nat.mul_le_mul (weight i).lt.le (small i j).le).trans_lt ?_
    omega

/-- The list holds weights for `w last`, `w (last - 1)`, and so on. -/
structure AreWeights (weights : List ℕ) (w : ℤ → ℝ) (last : ℤ) : Prop where
  few : weights.length ≤ 1000
  weight : ∀ k : ℕ, IsWeight (weights[k]?.getD 0) (w (last - k))

theorem Rows.weighted_eq (t : Rows) (weights : List ℕ) (n : ℕ) :
    t.weighted weights n =
      ((List.range (min weights.length n)).map fun k => weights[k]?.getD 0 * t.row (n - (k + 1))).sum := by
  induction weights generalizing n with
  | nil => simp [weighted]
  | cons w weights ih =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [show t.weighted (w :: weights) (n + 1) = w * t.row n + t.weighted weights n from rfl, ih]
      simp [List.range_succ_eq_map, Function.comp_def]

/-- If the row `origin + z` is at most `F z`, then the weighted sum is at most a finite part of `∑ z, w z * F z`. -/
theorem AreWeights.entry_weighted_le {weights : List ℕ} {w F : ℤ → ℝ} {last origin top : ℤ} {t : Rows} {j : ℕ} {B : ℝ}
    (h : AreWeights weights w last) (small : t.Small) (htop : top = last + 1 + origin)
    (rows : ∀ i : ℕ, entry (t.row i) j ≤ F (i - origin)) (bound : ∀ s : Finset ℤ, ∑ z ∈ s, w z * F z ≤ B) :
    entry (roundDown (entryMask width blocks) (t.weighted weights top.toNat)) j ≤ B := by
  rw [t.weighted_eq]
  refine (entry_combination_le (by have := h.few; rw [List.length_range]; omega) h.weight (fun _ => small _) j).trans
    (le_trans ?_ (bound ((range (min weights.length top.toNat)).image fun k : ℕ => last - k)))
  rw [sum_image fun a _ b _ same => by simpa using same]
  refine List.sum_le_sum (l := List.range _) fun k hk => mul_le_mul_of_nonneg_left ?_ (h.weight k).nonneg
  exact (rows _).trans_eq (congrArg F (by have := List.mem_range.1 hk; omega))

end Bisection.Certificate
