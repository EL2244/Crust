import LpnToLwe.Circuits.Checked
import LpnToLwe.Determinant.Minors

/-!
# The determinant code

The bits of `y` are the coefficients of a sum of products of `r` minors, each `r × r`, of a matrix with `4 r` rows. The
bit `y T` is found by differentiating once for each entry on the diagonals of the minors of `T`.

We take the columns from last to first, and within a column the minors from last to first. The rows increase with the
number of the minor, so each derivative then falls on a single minor and removes its last row and column. This takes
the place of the count of permutations in Lemma 12.4.
-/

noncomputable section
namespace LpnToLwe.Determinant
open Complexity Finset

/-- The bits are indexed by arrays: row `a` of the `t`-th minor is row `2 (a + t) + T t a` of the matrix. -/
abbrev Tableau (r : ℕ) : Type := Fin r → Fin r → Fin 2

variable {K : Type} [Field K] {r i : ℕ}

/-- The rows of the `t`-th minor of `T`. -/
def Tableau.row (T : Tableau r) (t : Fin r) (a : ℕ) : Fin (4 * r) :=
  if h : a < r then ⟨2 * (a + t) + T t ⟨a, h⟩, by omega⟩ else ⟨0, by have := t.2; omega⟩

/-- The paper's `F`, the polynomial that encodes `y`. -/
def code (y : Tableau r → F2) (z : ℕ → Fin (4 * r) → K) : K := ∑ T : Tableau r, (y T).val * ∏ t, minor (T.row t) r z

/-- What is left of the `t`-th minor of `T'` when the derivatives for `T` have been taken in all columns from `n` on. -/
def remainder (T T' : Tableau r) (t : Fin r) (n : ℕ) (z : ℕ → Fin (4 * r) → K) : K :=
  𝟙[∀ a : Fin r, n ≤ a → T' t a = T t a] * minor (T'.row t) n z

/-- The derivative of the code in which the first `t` minors have `i + 1` columns left, and the others `i`. -/
def stage (T : Tableau r) (i t : ℕ) (y : Tableau r → F2) (z : ℕ → Fin (4 * r) → K) : K :=
  ∑ T', (y T').val * ∏ s : Fin r, remainder T T' s (if s.val < t then i + 1 else i) z

variable (T : Tableau r)

theorem stage_first : stage (K := K) T r 0 = code := by
  ext y z
  simp [stage, remainder, code, fun a : Fin r => not_le.2 a.2]

theorem stage_next : stage (K := K) T i r = stage T (i + 1) 0 := by ext; simp [stage]

theorem stage_last (y : Tableau r → F2) (z : ℕ → Fin (4 * r) → K) : stage T 0 0 y z = (y T).val := by
  rw [stage, Fintype.sum_eq_single T fun T' ne => ?_]
  · have empty (t) : minor (T.row t) 0 z = 1 := Matrix.det_isEmpty
    simp [remainder, empty]
  obtain ⟨t, ht⟩ := Function.ne_iff.1 ne
  rw [prod_eq_zero (mem_univ t) (by simp [remainder, ← funext_iff, ht]), mul_zero]

/-- The derivative for the `t`-th minor of `T` does not meet the rows of the earlier minors. -/
theorem differentiates_earlier (T' : Tableau r) (hi : i < r) {s t : Fin r} (lt : s.val < t.val) :
    Differentiates i 1 (1 : K) (Pi.single (T.row t i) 1) (remainder T T' s (i + 1)) fun _ => 0 := by
  have ne (b) (hb : b ≤ i) : T'.row s b ≠ T.row t i := by
    simp only [Tableau.row, dite_eq_left hi, dite_eq_left (hb.trans_lt hi), ne_eq, Fin.mk.injEq]
    omega
  refine ((differentiates_minor_succ (T'.row s) i _).const_mul _).congr fun z => ?_
  rw [minor_update_single _ z fun b hb => ne b hb.le, ite_eq_right (ne i le_rfl), mul_zero]

/-- It removes the last column from the `t`-th minor of `T'` if their last rows agree, and otherwise gives zero. -/
theorem differentiates_own (T' : Tableau r) (hi : i < r) (t : Fin r) :
    Differentiates i 1 (1 : K) (Pi.single (T.row t i) 1) (remainder T T' t (i + 1)) (remainder T T' t i) := by
  have ne (b) (hb : b < i) : T'.row t b ≠ T.row t i := by
    simp only [Tableau.row, dite_eq_left hi, dite_eq_left (hb.trans hi), ne_eq, Fin.mk.injEq]
    omega
  have last : T'.row t i = T.row t i ↔ T' t ⟨i, hi⟩ = T t ⟨i, hi⟩ := by simp [Tableau.row, hi, Fin.ext_iff]
  have agree : (∀ a : Fin r, i ≤ a → T' t a = T t a) ↔
      (∀ a : Fin r, i + 1 ≤ a → T' t a = T t a) ∧ T'.row t i = T.row t i := by
    refine ⟨fun h => ⟨fun a ha => h a (by omega), last.2 (h _ le_rfl)⟩, fun h a ha => ?_⟩
    obtain rfl | lt := ha.eq_or_lt
    exacts [last.1 h.2, h.1 a lt]
  refine ((differentiates_minor_succ (T'.row t) i _).const_mul _).congr fun z => ?_
  rw [minor_update_single _ z ne, remainder, agree]
  split_ifs with same <;> simp [same]

/-- Each stage is a derivative of the stage before it. -/
theorem differentiates_stage (hi : i < r) (t : Fin r) : ∃ e : K, ∀ y,
    Differentiates i r e (Pi.single (T.row t i) 1) (stage T i (t + 1) y) (stage T i t y) := by
  refine ⟨∑ s : Fin r, if s.val < t + 1 then 1 else 0, fun y => .sum _ fun T' => .const_mul ?_ _⟩
  conv => arg 2; rw [← Fintype.card_fin r]
  refine .prod t (by simpa using differentiates_own (K := K) T T' hi t) fun s ne => ?_
  obtain lt | gt := (Fin.val_ne_of_ne ne).lt_or_gt
  · simp only [ite_eq_left lt, ite_eq_left (Nat.lt_add_one_of_lt lt), and_true]
    exact differentiates_earlier T T' hi lt
  · simp only [ite_eq_right (show ¬s.val < t by omega), ite_eq_right (show ¬s.val < t + 1 by omega), and_true]
    exact ((differentiates_minor (T'.row s) i _).const_mul _).congr fun _ => mul_zero _

theorem degreeAlong_code (hr : 0 < r) (y : Tableau r → F2) : DegreeAlong (r - 1) r (code (K := K) y) := by
  obtain ⟨e, H⟩ := differentiates_stage (K := K) 0 (Nat.sub_one_lt_of_lt hr) ⟨r - 1, by omega⟩
  obtain ⟨D, hD, -⟩ := H y
  simpa only [Nat.sub_add_cancel hr, stage_next, stage_first] using hD.degree

end LpnToLwe.Determinant
