import Mathlib

/-! # Rounding estimates so that equal numbers get equal colors

A grid can be shifted so that it keeps away from a few given numbers. Then every good estimate of one of them is rounded in the
same way. The paper looks for a gap among the estimates (Lemma 11.2, Step 3). Here the solver tries all the shifts. -/

noncomputable section
namespace SymmetricActions.Solver

variable {γ z v : ℝ} {M o : ℕ}

/-- The cell of `z` in the grid of width `γ` that is shifted by `o / M` of a cell. -/
def cell (γ : ℝ) (M o : ℕ) (z : ℝ) : ℕ := ⌊z / γ + o / M⌋₊

theorem abs_sub_lt_of_cell_eq (pos : 0 < γ) (hz : 0 ≤ z) (hv : 0 ≤ v) (eq : cell γ M o z = cell γ M o v) : |z - v| < γ := by
  have same : ⌊z / γ + o / M⌋ = ⌊v / γ + o / M⌋ := by
    rwa [← Int.natCast_floor_eq_floor (by positivity), ← Int.natCast_floor_eq_floor (by positivity), Nat.cast_inj]
  have near := Int.abs_sub_lt_one_of_floor_eq_floor same
  rwa [add_sub_add_right_eq_sub, ← sub_div, abs_div, abs_of_pos pos, div_lt_one pos] at near

theorem cell_lt {b : ℕ} (pos : 0 < γ) (wide : 1 / 2 ^ b ≤ γ) (lt : o < M) (nonneg : 0 ≤ z) (le : z ≤ 1) :
    cell γ M o z < 2 ^ (b + 1) := by
  have shift : (o : ℝ) / M < 1 := (div_lt_one (by exact_mod_cast o.zero_le.trans_lt lt)).2 (by exact_mod_cast lt)
  have cells : z / γ ≤ 2 ^ b := by
    rw [div_le_iff₀ (by positivity)] at wide
    rw [div_le_iff₀ pos]
    linarith
  rw [cell, Nat.floor_lt (by positivity), pow_succ]
  push_cast
  linarith [one_le_pow₀ (n := b) (by norm_num : (1 : ℝ) ≤ 2)]

/-- Each number rules out one shift at most. -/
theorem exists_shift {ι : Type} [Fintype ι] (v : ι → ℝ) (pos : 0 < γ) (few : Fintype.card ι < M) :
    ∃ o < M, ∀ i z, 0 ≤ v i → 0 ≤ z → |z - v i| < γ / (2 * M) → cell γ M o z = cell γ M o (v i) := by
  have hM : (0 : ℝ) < M := by exact_mod_cast (Nat.zero_le _).trans_lt few
  let bad (i : ι) : ℕ := (-⌊v i / γ * M + 1 / 2⌋ % M).toNat
  obtain ⟨o, lt, free⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := Finset.univ.image bad) (t := Finset.range M)
    (Finset.card_image_le.trans_lt (by simpa using few))
  rw [Finset.mem_range] at lt
  refine ⟨o, lt, fun i z hv hz near => ?_⟩
  have away (m : ℕ) (above : m - 1 / (2 * M) < v i / γ + o / M) (below : v i / γ + o / M < m + 1 / (2 * M)) : False := by
    have floor : ⌊v i / γ * M + 1 / 2⌋ = (m : ℤ) * M - o := by
      have half : 1 / (2 * (M : ℝ)) * M = 1 / 2 := by field_simp
      have whole : (o : ℝ) / M * M = o := by field_simp
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith [mul_lt_mul_of_pos_right above hM, mul_lt_mul_of_pos_right below hM]
    refine free (Finset.mem_image.2 ⟨i, Finset.mem_univ i, ?_⟩)
    simp only [bad, floor, neg_sub, Int.sub_mul_emod_self_right]
    rw [Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
  have close {a b : ℝ} (h : a - b < γ / (2 * M)) : a / γ < b / γ + 1 / (2 * M) := by
    rw [← sub_lt_iff_lt_add', ← sub_div, div_lt_iff₀ pos]
    exact h.trans_eq (by field_simp)
  have up := close (abs_lt.1 near).2
  have down := close (a := v i) (b := z) (by linarith [(abs_lt.1 near).1])
  have gap : (0 : ℝ) < 1 / (2 * M) := by positivity
  have floor_le := Nat.floor_le (by positivity : 0 ≤ v i / γ + o / M)
  have lt_floor := Nat.lt_floor_add_one (v i / γ + o / M)
  rw [cell, cell, Nat.floor_eq_iff (by positivity)]
  exact ⟨not_lt.1 fun h => away ⌊v i / γ + o / M⌋₊ (by linarith) (by linarith),
    not_le.1 fun h => away (⌊v i / γ + o / M⌋₊ + 1) (by push_cast; linarith) (by push_cast; linarith)⟩

end SymmetricActions.Solver
