import Mathlib

/-!
# Solvability as a comparison of ranks

The rank operator sees matrices of zeros and ones, which we give as relations between rows and columns. Repeating rows or
columns changes neither the rank of a matrix nor the solvability of a system.
-/

noncomputable section
namespace TractableCSP.RankLogic
open Function Classical

variable {p : ℕ} {E E' U U' : Type}

/-- The rank modulo p of the matrix that has a one where the relation holds. -/
def rankMod (p : ℕ) [Fintype U] (entry : E → U → Prop) : ℕ :=
  Matrix.rank (Matrix.of fun e u => if entry e u then (1 : ZMod p) else 0)

/-- A system of equations e in unknowns u is solvable modulo p. Each equation says that the unknowns that occur in it add
up to one, or to zero. -/
def SolvableMod (p : ℕ) [Fintype U] (occurs : E → U → Prop) (one : E → Prop) : Prop :=
  ∃ μ : U → ZMod p, ∀ e, ∑ u, (if occurs e u then μ u else 0) = if one e then 1 else 0

variable {_ : Fintype U} {_ : Fintype U'} {row : E' → E} {column : U' → U}

theorem rankMod_repeat (prime : p.Prime) (rows : Surjective row) (columns : Surjective column) {entry : E → U → Prop}
    {entry' : E' → U' → Prop} (same : ∀ e u, entry' e u ↔ entry (row e) (column u)) :
    rankMod p entry' = rankMod p entry := by
  have := Fact.mk prime
  obtain rfl : entry' = fun e u => entry (row e) (column u) := funext fun e => funext fun u => propext (same e u)
  let A : Matrix E U (ZMod p) := Matrix.of fun e u => if entry e u then 1 else 0
  have back : (A.submatrix row column).submatrix (surjInv rows) (surjInv columns) = A := by
    ext e u
    simp only [Matrix.submatrix_apply, surjInv_eq]
  exact le_antisymm (A.rank_submatrix_le row column)
    ((congrArg Matrix.rank back).ge.trans (Matrix.rank_submatrix_le _ _ _))

/-- **A system is solvable if and only if its right side, as a further column, has no more effect on the rank than a
column of zeros.** -/
theorem solvableMod_iff_rank (prime : p.Prime) (occurs : E → U → Prop) (one : E → Prop) :
    SolvableMod p occurs one ↔ rankMod p (fun e (u : Option U) => u.elim False (occurs e)) =
      rankMod p (fun e (u : Option U) => u.elim (one e) (occurs e)) := by
  have := Fact.mk prime
  let vector (b : E → Prop) (e : E) : ZMod p := if b e then 1 else 0
  let columns := Set.range fun u => vector (occurs · u)
  have rank (b : E → Prop) : rankMod p (fun e (u : Option U) => u.elim (b e) (occurs e)) =
      Module.finrank (ZMod p) (Submodule.span (ZMod p) (insert (vector b) columns)) := by
    rw [rankMod, Matrix.rank_eq_finrank_span_cols, Option.range_eq]
    rfl
  have solvable : SolvableMod p occurs one ↔ vector one ∈ Submodule.span (ZMod p) columns := by
    simp [SolvableMod, columns, vector, Submodule.mem_span_range_iff_exists_fun, funext_iff]
  have zero : vector (fun _ => False) = 0 := funext fun _ => ite_eq_right id
  rw [solvable, rank one, rank fun _ => False, zero, Submodule.span_insert_eq_span (Submodule.zero_mem _)]
  refine ⟨fun mem => by rw [Submodule.span_insert_eq_span mem], fun same => ?_⟩
  have : FiniteDimensional (ZMod p) (Submodule.span (ZMod p) (insert (vector one) columns)) :=
    FiniteDimensional.span_of_finite _ ((Set.finite_range _).insert _)
  rw [Submodule.eq_of_le_of_finrank_eq (Submodule.span_mono (Set.subset_insert _ _)) same]
  exact Submodule.subset_span (Set.mem_insert _ _)

theorem solvableMod_repeat (prime : p.Prime) (rows : Surjective row) (columns : Surjective column)
    (occurs : E → U → Prop) (one : E → Prop) :
    SolvableMod p (fun e u => occurs (row e) (column u)) (fun e => one (row e)) ↔ SolvableMod p occurs one := by
  have columns' : Surjective (Option.map column) := fun
    | none => ⟨none, rfl⟩
    | some u => (columns u).elim fun u' h => ⟨some u', congrArg some h⟩
  rw [solvableMod_iff_rank prime, solvableMod_iff_rank prime]
  apply Eq.congr <;> exact rankMod_repeat prime rows columns' fun e u => by cases u <;> rfl

end TractableCSP.RankLogic
