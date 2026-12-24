import TriangleKeys.Models.LowerBounds.Reading

/-! # Matrix products and triangles depend on quadratically many entries -/

namespace TriangleKeys.LowerBounds
open Finset

variable {I J X : Type} [Written I] [Written J] [Written X] [Finite I] [Finite J] [Nonempty I] [Nonempty J]

/-- Each written bit of a table belongs to one entry. -/
private theorem exists_entry (k : ℕ) : ∃ (i : I) (k' : ℕ), ∀ x : I → X, bit x k = bit (x i) k' := by
  rcases lt_or_ge k (length (I → X)) with inside | beyond
  · rw [length_table] at inside
    refine ⟨enumerate I ⟨k / length X, Nat.div_lt_of_lt_mul (inside.trans_eq (mul_comm ..))⟩, k % length X, fun x => ?_⟩
    have pos : 0 < length X := Nat.pos_of_mul_pos_left (k.zero_le.trans_lt inside)
    rw [← bit_table _ _ (Nat.mod_lt _ pos), rank_enumerate, Nat.div_add_mod']
  · exact ⟨Classical.arbitrary I, length X, fun x => by rw [bit_of_le _ beyond, bit_of_le _ le_rfl]⟩

variable (I J X) in
/-- Each written bit of a matrix belongs to one cell. -/
private theorem exists_cell (k : ℕ) : ∃ i j, ∀ M M' : I → J → X, bit M k ≠ bit M' k → M i j ≠ M' i j := by
  obtain ⟨i, k', row⟩ := exists_entry (I := I) (X := J → X) k
  obtain ⟨j, _, column⟩ := exists_entry (I := J) (X := X) k'
  exact ⟨i, j, fun M M' => mt fun eq => by rw [row, row, column, column, eq]⟩

/-- If the left factor consists of ones, then a single one anywhere in the right factor shows in the first row of the
product. -/
theorem sensitive_matrixProduct (r s : ℕ) [NeZero r] [NeZero s] : Sensitive (matrixProduct r s) (s * s) s := by
  let ones : Matrix (Fin r) (Fin s) F2 := .of fun _ _ => 1
  let single (e : Fin s × Fin s) : Matrix (Fin s) (Fin s) F2 := .single e.1 e.2 1
  have firstRow (M : Matrix (Fin r) (Fin s) F2) (l : Fin s) : bit M l = M 0 l := by
    have row := bit_table (k := l) (fun i l => M i l) 0 (by simp)
    have entry := bit_table (k := 0) (M 0) l one_pos
    simp only [rank_fin, Fin.val_zero, zero_mul, zero_add, length_bit, mul_one, add_zero] at row entry
    exact row.trans entry
  refine ⟨Fin s × Fin s, inferInstance, (ones, 0), fun e => (ones, single e), range s, by simp, (card_range s).le,
    fun k e e' => ?_, fun e => ⟨e.2, mem_range.2 e.2.2, by simp [firstRow, matrixProduct, ones, single]⟩⟩
  obtain ⟨j, l, cell⟩ := exists_cell (Fin s) (Fin s) F2 (k - length (Matrix (Fin r) (Fin s) F2))
  have located (e) (differs : bit (ones, single e) k ≠ bit (ones, (0 : Matrix (Fin s) (Fin s) F2)) k) : e = (j, l) := by
    have changed : single e j l ≠ 0 :=
      cell (single e) 0 fun same => differs (by rw [bit_pair, bit_pair]; exact congrArg _ same)
    simpa [single, Matrix.single_apply, Prod.ext_iff] using changed
  exact fun differs differs' => (located e differs).trans (located e' differs').symm

open SimpleGraph in
/-- A star has no triangle, and an edge between any two of its leaves makes one. -/
theorem sensitive_triangles {n h : ℕ} (lt : 2 * h < n) : Sensitive (HasClique 3 n) (h * h) 1 := by
  have : NeZero n := ⟨by omega⟩
  let star : SimpleGraph (Fin n) := starGraph ⟨2 * h, lt⟩
  let withEdge (e : Fin h × Fin h) : SimpleGraph (Fin n) := star ⊔ edge ⟨e.1, by omega⟩ ⟨h + e.2, by omega⟩
  have none : ¬HasClique 3 n star := not_exists.2 ((isAcyclic_starGraph _).cliqueFree le_rfl)
  have some (e) : HasClique 3 n (withEdge e) := ⟨{⟨2 * h, lt⟩, ⟨e.1, by omega⟩, ⟨h + e.2, by omega⟩}, by
    simp only [is3Clique_triple_iff, withEdge, star, sup_adj, starGraph_adj, edge_adj]
    grind⟩
  refine ⟨Fin h × Fin h, inferInstance, star, withEdge, {0}, by simp, le_rfl, fun k e e' => ?_,
    fun e => by simp [bit, write, none, some e]⟩
  obtain ⟨v, w, cell⟩ := exists_cell (Fin n) (Fin n) Prop k
  have located (e) (differs : bit (withEdge e) k ≠ bit star k) : e.1 = min v.val w ∧ h + e.2 = max v.val w := by
    have changed := cell (withEdge e).Adj star.Adj differs
    simp only [withEdge, sup_adj, edge_adj] at changed
    grind
  grind

end TriangleKeys.LowerBounds
