import RigidMatrices.Decomposition.Sparse
import RigidMatrices.Checking.Data

/-! # Sparse matrices as lists of their nonzero entries -/

noncomputable section

namespace RigidMatrices

/-- A matrix with `τ` listed positions in each row. Entries at other positions count as zero. So that an entry can be
looked up without a search, `place u v` says where to look for the column `v` in the list of the row `u`. -/
structure SparseMatrix (τ m n : ℕ) (R : Type) where
  value : Fin m → Fin n → R
  column : Fin m → Fin τ → Fin n
  place : Fin m → Fin n → Fin τ

namespace SparseMatrix

variable {τ m n : ℕ} {R : Type}

instance [Data R] : Data (SparseMatrix τ m n R) := .comap fun S => (S.value, S.column, S.place)

variable [Zero R]

/-- The matrix that the lists describe. -/
def toMatrix (S : SparseMatrix τ m n R) : Matrix (Fin m) (Fin n) R :=
  .of fun u v => if S.column u (S.place u v) = v then S.value u v else 0

theorem column_place (S : SparseMatrix τ m n R) {u v} (h : S.toMatrix u v ≠ 0) : S.column u (S.place u v) = v :=
  of_not_not fun ne => h (ite_eq_right ne)

end SparseMatrix

variable {τ m n : ℕ} {R : Type} [Zero R] {G : Matrix (Fin m) (Fin n) R}

theorem RowSparse.of_lists (column : Fin m → Fin τ → Fin n) (covers : ∀ u v, G u v ≠ 0 → ∃ i, column u i = v) :
    RowSparse τ G := fun u =>
  ⟨Finset.univ.image (column u), Finset.card_image_le.trans (by simp), fun v out =>
    of_not_not fun ne => out (by simpa using covers u v ne)⟩

theorem RowSparse.exists_lists (h : RowSparse τ G) (hτ : 0 < τ) (hn : 0 < n) :
    ∃ (column : Fin m → Fin τ → Fin n) (place : Fin m → Fin n → Fin τ),
      ∀ u v, G u v ≠ 0 → column u (place u v) = v := by
  choose support card zero using h
  have listed (u : Fin m) (v : Fin n) : ∃ i : Fin τ, G u v ≠ 0 → (support u).toList.getD i ⟨0, hn⟩ = v := by
    by_cases mem : v ∈ support u
    · obtain ⟨i, lt, eq⟩ := List.getElem_of_mem (Finset.mem_toList.2 mem)
      exact ⟨⟨i, lt.trans_le (by simpa using card u)⟩, fun _ => (List.getD_eq_getElem _ _ lt).trans eq⟩
    · exact ⟨⟨0, hτ⟩, fun ne => (ne (zero u v mem)).elim⟩
  choose place spec using listed
  exact ⟨fun u i => (support u).toList.getD i ⟨0, hn⟩, place, spec⟩

theorem SparseMatrix.rowSparse (S : SparseMatrix τ m n R) : RowSparse τ S.toMatrix :=
  .of_lists S.column fun _ _ ne => ⟨_, S.column_place ne⟩

theorem SparseMatrix.exists_eq (h : RowSparse τ G) (hτ : 0 < τ) (hn : 0 < n) :
    ∃ S : SparseMatrix τ m n R, S.toMatrix = G := by
  obtain ⟨column, place, listed⟩ := h.exists_lists hτ hn
  exact ⟨⟨G, column, place⟩, Matrix.ext fun u v => ite_eq_left_iff.2 fun out => (of_not_not (mt (listed u v) out)).symm⟩

end RigidMatrices
