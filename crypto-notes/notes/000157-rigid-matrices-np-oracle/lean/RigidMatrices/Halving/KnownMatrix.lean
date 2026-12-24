import RigidMatrices.Checking.SparseMatrix

/-!
# The sparse matrices that a system may mention

They have at most `N ^ (1/16)` nonzero entries in each row and each column. The verifier is given a list for each row
and a list for each column, and an entry counts only if it is in both. So there is nothing to check.
-/

noncomputable section

namespace RigidMatrices

theorem Sparse.permMatrix {n R : Type} [DecidableEq n] [Zero R] [One R] (π : Equiv.Perm n) :
    Sparse 1 (π.permMatrix R) := by
  have rows (π : Equiv.Perm n) : RowSparse 1 (π.permMatrix R) := fun u =>
    ⟨{π u}, by simp, by simp +contextual [eq_comm]⟩
  exact ⟨rows π, by simpa only [Matrix.transpose_permMatrix] using rows π⁻¹⟩

theorem RowSparse.exists_sparseMatrix {ν a : ℕ} {R : Type} [Zero R] {M : Square (2 ^ ν) R} (h : RowSparse (2 ^ a) M) :
    ∃ G : SparseMatrix (2 ^ a) (2 ^ ν) (2 ^ ν) R, G.toMatrix = M :=
  SparseMatrix.exists_eq h (Nat.two_pow_pos a) (Nat.two_pow_pos ν)

/-- An `N ^ (1/16)`-sparse matrix of order `N = 2 ^ ν`, given by lists. -/
structure KnownMatrix (ν : ℕ) (R : Type) where
  (rows columns : SparseMatrix (2 ^ (ν / 16)) (2 ^ ν) (2 ^ ν) R)

namespace KnownMatrix

variable {ν : ℕ} {R : Type}

instance [Data R] : Data (KnownMatrix ν R) := .comap fun G => (G.rows, G.columns)

variable [CommRing R]

open Classical in
/-- The matrix that the lists stand for. -/
def toMatrix (G : KnownMatrix ν R) : Square (2 ^ ν) R :=
  .of fun u v => if G.columns.toMatrix v u = 0 then 0 else G.rows.toMatrix u v

theorem sparse (G : KnownMatrix ν R) : Sparse (2 ^ (ν / 16)) G.toMatrix :=
  ⟨G.rows.rowSparse.of_support fun u v zero => by simp [toMatrix, zero],
    G.columns.rowSparse.of_support fun _ _ zero => ite_eq_left zero⟩

/-- Every matrix that is sparse enough has such lists. -/
theorem exists_eq {M : Square (2 ^ ν) R} (h : Sparse (2 ^ (ν / 16)) M) : ∃ G : KnownMatrix ν R, G.toMatrix = M := by
  obtain ⟨rows, byRows⟩ := h.rows.exists_sparseMatrix
  obtain ⟨columns, byColumns⟩ := h.columns.exists_sparseMatrix
  exact ⟨⟨rows, columns⟩, Matrix.ext fun u v => by simp +contextual [toMatrix, byRows, byColumns]⟩

instance : Nonempty (KnownMatrix ν R) := (exists_eq .zero).nonempty

end KnownMatrix

end RigidMatrices
