import RigidMatrices.Checking.Rules.Listed

/-!
# Checks on sparse matrices

With `τ` terms in a row, an entry costs `τ`. So equality and sparsity are checked at cost `N τ²`, and not `N²`.
-/

noncomputable section

namespace RigidMatrices

open Finset Matrix

variable {Γ : Type} [Context Γ] {K : Type} [CommRing K] [Data K] [Word K] [Finite K] {N n a b e s : Γ → ℕ}
  {G H : ∀ γ, Square (N γ) (Fin (n γ) → K)}

/-- An entry is found by going through the list of its row. -/
theorem Listed.reads (h : Listed a G) : Reads .polylog (fun γ => 2 ^ a γ) G := by
  obtain ⟨hN, hn, few, τ, column, value, hτ, size, hcolumn, hvalue, same⟩ := h
  exact Reads.congr (f := fun γ => Matrix.of fun u v => ∑ i, if column γ u i = v then value γ u i else 0) (by checkable)
    fun γ => Matrix.ext (same γ)

/-- A condition on the nonzero entries is checked at the listed positions only. -/
@[checkable] theorem Listed.forall_nonzero {P : ∀ γ, Fin (N γ) → Fin (N γ) → Prop} (h : Listed a G)
    (rows : HasExponent b N) (le : ∀ γ, b γ + 2 * a γ ≤ e γ)
    (hP : Checkable (fun x : Σ x : Σ γ, Fin (N γ), Fin (N x.1) => e x.1.1 - b x.1.1 - a x.1.1)
      fun x => P x.1.1 x.1.2 x.2) :
    Checkable e fun γ => ∀ u v, G γ u v ≠ 0 → P γ u v := by
  have hG := h.reads
  obtain ⟨hN, hn, few, τ, column, value, hτ, size, hcolumn, -, same⟩ := h
  refine Checks.congr (P := fun γ => ∀ u i, G γ u (column γ u i) = 0 ∨ P γ u (column γ u i)) (by checkable) fun γ =>
    ⟨fun all u i => or_iff_not_imp_left.2 (all _ _), fun all u v ne => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, column γ u i = v :=
    of_not_not fun out => ne ((same γ u v).trans (sum_eq_zero fun i _ => ite_eq_right fun eq => out ⟨i, eq⟩))
  exact (all u i).resolve_left ne

@[checkable] theorem Listed.eq (h : Listed a fun γ => G γ - H γ) (rows : HasExponent b N)
    (le : ∀ γ, b γ + 2 * a γ ≤ e γ) : Checkable e fun γ => G γ = H γ :=
  (h.forall_nonzero (P := fun _ _ _ => False) rows le .const).congr fun γ => by simp [← Matrix.ext_iff, sub_eq_zero]

/-- A certificate of sparsity gives each nonzero entry its own place in a list of length `s`. -/
theorem rowSparse_iff_places {R : Type} [Zero R] {N s : ℕ} {G : Square N R} : RowSparse s G ↔
    ∃ (column : Fin N → Fin s → Fin N), ∀ u v, G u v ≠ 0 → ∃ i, column u i = v := by
  refine ⟨fun h => ?_, fun ⟨column, covers⟩ => .of_lists column covers⟩
  by_cases proper : 0 < s ∧ 0 < N
  · obtain ⟨column, place, listed⟩ := h.exists_lists proper.1 proper.2
    exact ⟨column, fun u v ne => ⟨_, listed u v ne⟩⟩
  · refine ⟨fun u _ => u, fun u v ne => ?_⟩
    obtain ⟨support, card, zero⟩ := h u
    exact (proper ⟨(card_pos.2 ⟨v, of_not_not (mt (zero v) ne)⟩).trans_le card, u.pos⟩).elim

@[checkable] theorem Listed.rowSparse (h : Listed a G) (rows : HasExponent b N) (le : ∀ γ, b γ + 2 * a γ ≤ e γ)
    (hs : Accessible s) : Checkable e fun γ => RowSparse (s γ) (G γ) := by
  simp only [rowSparse_iff_places]
  checkable [h.order]

@[checkable] theorem Listed.sparse (h : Listed a G) (rows : HasExponent b N) (le : ∀ γ, b γ + 2 * a γ ≤ e γ)
    (hs : Accessible s) : Checkable e fun γ => Sparse (s γ) (G γ) := by
  refine Checks.congr (P := fun γ => RowSparse (s γ) (G γ) ∧
    ∃ row : Fin (N γ) → Fin (s γ) → Fin (N γ), ∀ u v, G γ u v ≠ 0 → ∃ i, row v i = u)
    (by checkable [h.order]) fun γ => ?_
  exact ⟨fun h => ⟨h.rows, (rowSparse_iff_places.1 h.columns).imp fun _ h u v => h v u⟩,
    fun h => ⟨h.1, rowSparse_iff_places.2 (h.2.imp fun _ h v u => h u v)⟩⟩

/-! ## Decompositions of dense matrices

These rules let the tactic show that having a decomposition is in NP. -/

open Classical in
@[checkable] theorem Rewrite.rowSparse {ι κ R : Type} [Zero R] [Fintype κ] {s : ℕ} {G : Matrix ι κ R} :
    RowSparse s G ↔ ∀ u, #{v | G u v ≠ 0} ≤ s := RowSparse.iff_card

attribute [checkable] Decomposable.iff_factors

end RigidMatrices
