import CircularFlows.Planar.Duality

/-! # The square grid has a dual

Its faces are the unit squares and the outer face. A function whose sum around every square is zero has a potential: sum it
along the bottom row, and then up the columns. -/

namespace CircularFlows
open CircularFlows Finset

/-- The horizontal and the vertical edges of a grid of `N` by `N` squares. -/
abbrev GridEdge (N : ℕ) := Fin N × Fin (N + 1) ⊕ Fin (N + 1) × Fin N

/-- The grid of `N` by `N` squares. -/
def grid (N : ℕ) : Multigraph (Fin (N + 1) × Fin (N + 1)) (GridEdge N) where
  tail | .inl (i, j) => (i.castSucc, j) | .inr (i, j) => (i, j.castSucc)
  head | .inl (i, j) => (i.succ, j) | .inr (i, j) => (i, j.succ)

/-- Each edge of the grid, from the face on its left to the face on its right. The outer face is `none`. -/
def gridDual (N : ℕ) : Multigraph (Option (Fin N × Fin N)) (GridEdge N) where
  tail
    | .inl (i, j) => j.lastCases none fun j => some (i, j)
    | .inr (i, j) => i.cases none fun i => some (i, j)
  head
    | .inl (i, j) => j.cases none fun j => some (i, j)
    | .inr (i, j) => i.lastCases none fun i => some (i, j)

variable {N : ℕ}

/-- The boundary at a square is the sum around it. -/
theorem boundary_gridDual (f : GridEdge N → ℝ) (i j : Fin N) : (gridDual N).boundary f (some (i, j)) =
    f (.inl (i, j.castSucc)) + f (.inr (i.succ, j)) - (f (.inl (i, j.succ)) + f (.inr (i.castSucc, j))) := by
  rw [← sum_pair (f := f) Sum.inl_ne_inr, ← sum_pair (f := f) Sum.inl_ne_inr, Multigraph.boundary]
  congr 2 <;> ext (⟨a, b⟩ | ⟨a, b⟩) <;> simp only [mem_filter]
  · induction b using Fin.lastCases <;> simp [gridDual, (Fin.castSucc_lt_last j).ne']
  · induction a using Fin.cases <;> simp [gridDual, (Fin.succ_ne_zero i).symm]
  · induction b using Fin.cases <;> simp [gridDual, (Fin.succ_ne_zero j).symm]
  · induction a using Fin.lastCases <;> simp [gridDual, (Fin.castSucc_lt_last i).ne']

/-- Every function on the edges of a path has a potential. -/
private theorem exists_potential (f : Fin N → ℝ) : ∃ x : Fin (N + 1) → ℝ, x 0 = 0 ∧ ∀ i, f i = x i.castSucc - x i.succ :=
  ⟨-Fin.partialSum f, by simp, by simp [Fin.partialSum_succ]⟩

theorem gridDual_isDualOf (N : ℕ) : (gridDual N).IsDualOf (grid N) := by
  refine fun f => ⟨fun flow => ?_, fun ⟨x, hx⟩ => ?_⟩
  · obtain ⟨row, -, along⟩ := exists_potential fun i => f (.inl (i, 0))
    choose column zero up using fun i => exists_potential fun j => f (.inr (i, j))
    refine ⟨fun v => row v.1 + column v.1 v.2, ?_⟩
    rintro (⟨i, j⟩ | ⟨i, j⟩) <;> simp only [grid]
    · induction j using Fin.induction with
      | zero => simpa [zero] using along i
      | succ j below => linarith [boundary_gridDual f i j, flow (some (i, j)), up i.succ j, up i.castSucc j]
    · linarith [up i j]
  · have squares (c) : (gridDual N).boundary f (some c) = 0 := by
      simp only [boundary_gridDual f c.1 c.2, hx, grid]
      ring
    rintro (_ | c)
    · -- All the boundaries add up to zero, so this holds at the outer face too.
      have := (gridDual N).sum_boundary_univ f
      rwa [Fintype.sum_option, sum_eq_zero fun c _ => squares c, add_zero] at this
    · exact squares c

/-- **The grid has a dual.** -/
theorem grid_hasDual (N : ℕ) : (grid N).HasDual := ⟨_, inferInstance, _, gridDual_isDualOf N⟩

end CircularFlows
