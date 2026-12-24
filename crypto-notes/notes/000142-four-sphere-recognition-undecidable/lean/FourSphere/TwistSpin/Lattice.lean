import Mathlib

/-!
# Paths in the cubic lattice

Space is cut into vertices, open edges, open squares and open cubes, and each of these cells is named by twice its
centre. A lattice path is a union of cells, so every question about where it goes is a question about integers.
-/
noncomputable section

namespace FourSphere.TwistSpin

open Set

/-- The index `2k` names the integer `k`, and `2k + 1` names the open interval `(k, k + 1)`. -/
def index (x : ℝ) : ℤ := ⌊x⌋ + ⌈x⌉

variable {x u : ℝ} {k : ℤ}

theorem index_int (k : ℤ) : index k = 2 * k := by simp [index, two_mul]

theorem index_eq_odd (above : k < x) (below : x < k + 1) : index x = 2 * k + 1 := by
  rw [index, Int.floor_eq_iff.2 ⟨above.le, below⟩, (Int.ceil_eq_iff (z := k + 1)).2 (by simp [above, below.le])]
  omega

theorem index_cases (x : ℝ) : ∃ k : ℤ, x = k ∧ index x = 2 * k ∨ (k < x ∧ x < k + 1) ∧ index x = 2 * k + 1 :=
  ⟨⌊x⌋, (Int.floor_le x).eq_or_lt.imp (fun h => ⟨h.symm, (congrArg index h.symm).trans (index_int _)⟩)
    fun h => ⟨⟨h, Int.lt_floor_add_one x⟩, index_eq_odd h (Int.lt_floor_add_one x)⟩⟩

theorem lt_iff_lt_index : k < x ↔ 2 * k < index x := by
  have := Int.floor_le_ceil x; have := Int.ceil_le_floor_add_one x
  rw [← Int.lt_ceil, index]; omega

theorem lt_iff_index_lt : x < k ↔ index x < 2 * k := by
  have := Int.floor_le_ceil x; have := Int.ceil_le_floor_add_one x
  rw [← Int.floor_lt, index]; omega

theorem eq_of_index_eq (h : index x = 2 * k) : x = k :=
  le_antisymm (not_lt.1 (by rw [lt_iff_lt_index]; omega)) (not_lt.1 (by rw [lt_iff_index_lt]; omega))

/-- Space, and the cubic lattice in it. -/
abbrev Triple (α : Type) : Type := α × α × α

def toReal (v : Triple ℤ) : Triple ℝ := (v.1, v.2.1, v.2.2)

/-- The cell of the lattice that contains a point. -/
def cellOf (p : Triple ℝ) : Triple ℤ := (index p.1, index p.2.1, index p.2.2)

/-- The six unit steps. -/
def steps : List (Triple ℤ) := [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)]

/-- The curve `γ` runs at unit speed along edges of the lattice, and is at the vertex `v k` at time `k`. -/
def IsLatticePath (v : ℤ → Triple ℤ) (γ : ℝ → Triple ℝ) : Prop :=
  ∀ k : ℤ, ∃ d ∈ steps, v (k + 1) = v k + d ∧ ∀ u ∈ Icc (0 : ℝ) 1, γ (k + u) = toReal (v k) + u • toReal d

/-- The vertices and edges of a lattice path, in order. -/
def cellAt (v : ℤ → Triple ℤ) (n : ℤ) : Triple ℤ := v (n / 2) + v ((n + 1) / 2)

variable {v : ℤ → Triple ℤ} {γ : ℝ → Triple ℝ}

theorem cellAt_even : cellAt v (2 * k) = v k + v k := by unfold cellAt; congr 2 <;> omega

theorem cellAt_odd : cellAt v (2 * k + 1) = v k + v (k + 1) := by unfold cellAt; congr 2 <;> omega

namespace IsLatticePath

variable (h : IsLatticePath v γ)
include h

theorem apply_int (k : ℤ) : γ k = toReal (v k) := by
  obtain ⟨_, -, -, line⟩ := h k
  simpa using line 0 (by simp)

theorem cellOf_apply (s : ℝ) : cellOf (γ s) = cellAt v (index s) := by
  obtain ⟨k, ⟨rfl, eq⟩ | ⟨⟨above, below⟩, eq⟩⟩ := index_cases s
  · rw [eq, cellAt_even, h.apply_int]
    simp only [cellOf, toReal, index_int, two_mul]
    rfl
  · obtain ⟨d, step, next, line⟩ := h k
    have coordinate (a : ℤ) {e : ℤ} (he : e = 0 ∨ e = 1 ∨ e = -1) : index (a + (s - k) * e) = a + (a + e) := by
      obtain rfl | rfl | rfl := he
      · simp [index_int, two_mul]
      · rw [index_eq_odd (k := a) (by simpa) (by simp; linarith)]; omega
      · rw [index_eq_odd (k := a - 1) (by push_cast; linarith) (by push_cast; linarith)]; omega
    obtain ⟨h₁, h₂, h₃⟩ := (by decide : ∀ d ∈ steps, (d.1 = 0 ∨ d.1 = 1 ∨ d.1 = -1) ∧
      (d.2.1 = 0 ∨ d.2.1 = 1 ∨ d.2.1 = -1) ∧ (d.2.2 = 0 ∨ d.2.2 = 1 ∨ d.2.2 = -1)) d step
    rw [eq, cellAt_odd, next, ← add_sub_cancel (k : ℝ) s, line _ ⟨by linarith, by linarith⟩]
    exact Prod.ext (coordinate _ h₁) (Prod.ext (coordinate _ h₂) (coordinate _ h₃))

/-- The path fills each of its cells. -/
theorem mem_range {p : Triple ℝ} {n : ℤ} (eq : cellOf p = cellAt v n) : p ∈ range γ := by
  obtain ⟨x, y, z⟩ := p
  obtain ⟨k, rfl | rfl⟩ := n.even_or_odd'
  · simp only [cellAt_even, cellOf, Prod.ext_iff, Prod.fst_add, Prod.snd_add, ← two_mul (α := ℤ)] at eq
    exact ⟨k, by rw [h.apply_int, eq_of_index_eq eq.1, eq_of_index_eq eq.2.1, eq_of_index_eq eq.2.2]; rfl⟩
  · obtain ⟨d, step, next, line⟩ := h k
    have coordinate {x : ℝ} {a e : ℤ} (he : |e| ≤ 1) (eq : index x = a + (a + e)) : ∃ u ∈ Icc (0 : ℝ) 1, x = a + u * e := by
      obtain rfl | rfl | rfl : e = 0 ∨ e = 1 ∨ e = -1 := by have := abs_le.1 he; omega
      · exact ⟨0, by simp, by simpa using eq_of_index_eq (by omega)⟩
      all_goals obtain ⟨j, ⟨-, _⟩ | ⟨⟨_, _⟩, _⟩⟩ := index_cases x; omega
      · obtain rfl : a = j := by omega
        exact ⟨x - a, ⟨by linarith, by linarith⟩, by simp⟩
      · obtain rfl : a = j + 1 := by omega
        exact ⟨j + 1 - x, ⟨by linarith, by linarith⟩, by simp⟩
    obtain ⟨h₁, h₂, h₃⟩ := (by decide : ∀ d ∈ steps, |d.1| ≤ 1 ∧ |d.2.1| ≤ 1 ∧ |d.2.2| ≤ 1) d step
    rw [cellAt_odd, next] at eq
    obtain ⟨u₁, m₁, rfl⟩ := coordinate (x := x) h₁ (congrArg (·.1) eq)
    obtain ⟨u₂, m₂, rfl⟩ := coordinate (x := y) h₂ (congrArg (·.2.1) eq)
    obtain ⟨u₃, m₃, rfl⟩ := coordinate (x := z) h₃ (congrArg (·.2.2) eq)
    obtain e | e | e :=
      (by decide : ∀ d ∈ steps, d.2.1 = 0 ∧ d.2.2 = 0 ∨ d.1 = 0 ∧ d.2.2 = 0 ∨ d.1 = 0 ∧ d.2.1 = 0) d step
    · exact ⟨_, (line u₁ m₁).trans (by simp [toReal, e])⟩
    · exact ⟨_, (line u₂ m₂).trans (by simp [toReal, e])⟩
    · exact ⟨_, (line u₃ m₃).trans (by simp [toReal, e])⟩

/-- Within one cell, the path does not repeat a point. -/
theorem eq_of_index_eq {s t : ℝ} (same : index s = index t) (eq : γ s = γ t) : s = t := by
  obtain ⟨k, ⟨rfl, _⟩ | ⟨⟨_, _⟩, _⟩⟩ := index_cases s <;> obtain ⟨j, ⟨rfl, _⟩ | ⟨⟨_, _⟩, _⟩⟩ := index_cases t <;>
    obtain rfl : k = j := by omega
  any_goals first | rfl | omega
  obtain ⟨d, step, -, line⟩ := h k
  rw [← add_sub_cancel (k : ℝ) s, ← add_sub_cancel (k : ℝ) t, line _ ⟨by linarith, by linarith⟩,
    line _ ⟨by linarith, by linarith⟩] at eq
  have := (by decide : ∀ d ∈ steps, d.1 ≠ 0 ∨ d.2.1 ≠ 0 ∨ d.2.2 ≠ 0) d step
  simp [toReal] at eq
  tauto

end IsLatticePath

end FourSphere.TwistSpin
