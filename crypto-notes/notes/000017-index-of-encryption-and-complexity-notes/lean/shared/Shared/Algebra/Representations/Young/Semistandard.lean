import Shared.Algebra.Representations.Young.Tableaux

/-! # Standard tableaux among the semistandard ones -/

open Finset YoungDiagram

/-- The standard tableaux of shape `μ` are the semistandard tableaux of that shape that have each of the entries
`0, …, n - 1` once. Here `cell i` is the place of the entry `i`. -/
theorem StandardTableau.exists_iff_semistandard {n : ℕ} (μ : YoungDiagram) (cell : Fin n → ℕ × ℕ) :
    (∃ T : StandardTableau n, T.shape = μ ∧ T.cell = cell) ↔
      univ.image cell = μ.cells ∧ ∃ S : SemistandardYoungTableau μ, ∀ i, S (cell i).1 (cell i).2 = i := by
  constructor
  · rintro ⟨T, rfl, rfl⟩
    let entry : ℕ × ℕ → ℕ := Function.extend T.cell Fin.val 0
    have hentry (i : Fin n) : entry (T.cell i) = i := T.injective.extend_apply _ _ i
    have hlt {c d : ℕ × ℕ} (h : c < d) (hd : d ∈ T.shape) : entry c < entry d := by
      obtain ⟨j, rfl⟩ := mem_shape.1 hd
      obtain ⟨i, hij, rfl⟩ := T.exists_le j c h.le
      rw [hentry, hentry]
      exact hij.lt_of_ne fun e => h.ne (congrArg _ e)
    exact ⟨rfl, ⟨fun i j => entry (i, j), fun h hd => (hlt (Prod.mk_lt_mk_iff_right.2 h) hd).le,
      fun h hd => hlt (Prod.mk_lt_mk_iff_left.2 h) hd, fun h => Function.extend_apply' _ _ _ (mt mem_shape.2 h)⟩, hentry⟩
  · rintro ⟨hμ, S, hS⟩
    have hmem (c) : c ∈ μ ↔ ∃ i, cell i = c := by rw [← mem_cells, ← hμ]; simp
    refine ⟨⟨cell, fun i j h => Fin.ext (by rw [← hS i, h, hS]), fun i c hc => ?_⟩, YoungDiagram.ext hμ, rfl⟩
    have hi := (hmem _).2 ⟨i, rfl⟩
    obtain ⟨j, rfl⟩ := (hmem c).1 (mem_of_le hc hi)
    refine ⟨j, ?_, rfl⟩
    rw [Fin.le_def, ← hS i, ← hS j]
    exact (S.row_weak_of_le hc.2 (μ.up_left_mem hc.1 le_rfl hi)).trans (S.col_weak hc.1 hi)
