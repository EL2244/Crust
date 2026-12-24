import Choiceless.Grid.Cells
/-! The boundary maps of the grid (Section 5.1). -/
namespace Choiceless
open Finset
noncomputable section

variable {p m : ℕ}

/-- The edge that leaves `v` in direction `i`, as a 1-chain. -/
def arrow (p : ℕ) (v : Vertex m) (i : Fin 3) : C₁ p m := fun e => if e.tail = v ∧ e.dir = i then 1 else 0

/-- The loop around the square at `v` that goes first in direction `i` and then in direction `j`. -/
def square (p : ℕ) (v : Vertex m) (i j : Fin 3) : C₁ p m :=
  arrow p v i + arrow p (shift v i) j - arrow p (shift v j) i - arrow p v j

/-- The boundary of a face is the signed sum of its four edges. -/
def Face.boundary (p : ℕ) (f : Face m) : C₁ p m := square p f.corner f.i f.j

/-- The boundary of a chain of edges. -/
def boundary₁ : C₁ p m →ₗ[ZMod p] C₀ p m := Fintype.linearCombination (ZMod p) (Edge.boundary p)

/-- The boundary of a chain of faces. -/
def boundary₂ : C₂ p m →ₗ[ZMod p] C₁ p m := Fintype.linearCombination (ZMod p) (Face.boundary p)

@[inherit_doc] scoped notation "∂₁" => boundary₁
@[inherit_doc] scoped notation "∂₂" => boundary₂

theorem boundary₁_def (φ : C₁ p m) : ∂₁ φ = ∑ e, φ e • e.boundary p := rfl
theorem boundary₂_def (a : C₂ p m) : ∂₂ a = ∑ f, a f • f.boundary p := rfl

theorem boundary₁_apply (φ : C₁ p m) (v : Vertex m) : ∂₁ φ v = ∑ e, φ e * e.boundary p v := by
  simp [boundary₁_def, Finset.sum_apply]

theorem boundary₂_apply (a : C₂ p m) (e : Edge m) : ∂₂ a e = ∑ f, a f * f.boundary p e := by
  simp [boundary₂_def, Finset.sum_apply]

theorem boundary₁_single (e : Edge m) : ∂₁ (Pi.single e 1 : C₁ p m) = e.boundary p := by simp [boundary₁]
theorem boundary₂_single (f : Face m) : ∂₂ (Pi.single f 1 : C₂ p m) = f.boundary p := by simp [boundary₂]

theorem arrow_eq_single (e : Edge m) : arrow p e.tail e.dir = Pi.single e 1 := by
  funext e'
  simp [arrow, Pi.single_apply, Edge.ext_iff]

theorem boundary₁_arrow {v : Vertex m} {i : Fin 3} (h : (v i : ℕ) < m) :
    ∂₁ (arrow p v i) = point p (shift v i) - point p v := by
  rw [arrow_eq_single ⟨v, i, h⟩, boundary₁_single]; rfl

/-! ## The boundary of a boundary is zero -/

theorem boundary₁_face (f : Face m) : ∂₁ (f.boundary p) = 0 := by
  have hj : (shift f.corner f.i f.j : ℕ) < m := by rw [shift_of_ne _ f.lt.ne']; exact f.inside.2
  have hi : (shift f.corner f.j f.i : ℕ) < m := by rw [shift_of_ne _ f.lt.ne]; exact f.inside.1
  rw [Face.boundary, square, map_sub, map_sub, map_add, boundary₁_arrow f.inside.1, boundary₁_arrow f.inside.2,
    boundary₁_arrow hi, boundary₁_arrow hj, shift_comm]
  abel

@[simp] theorem boundary_boundary (a : C₂ p m) : ∂₁ (∂₂ a) = 0 := by
  simp [boundary₂_def, map_sum, boundary₁_face]

/-- The coefficients of a boundary sum to zero, since every edge has two ends. -/
theorem sum_boundary (φ : C₁ p m) : ∑ v, ∂₁ φ v = 0 := by
  simp only [boundary₁_apply]
  rw [sum_comm]
  simp [← mul_sum, Edge.boundary]

/-! ## Which cells occur in a boundary -/

variable {v : Vertex m} {e : Edge m} {f : Face m}

theorem Edge.boundary_eq_zero (h : v ∉ e.vertices) : e.boundary p v = 0 := by
  rw [Edge.mem_vertices, not_or] at h
  simp [Edge.boundary, h.1, h.2]

theorem Edge.boundary_ne_zero_iff [Fact (1 < p)] : e.boundary p v ≠ 0 ↔ v ∈ e.vertices := by
  refine ⟨not_imp_comm.1 Edge.boundary_eq_zero, fun h => ?_⟩
  rcases Edge.mem_vertices.1 h with rfl | rfl <;> simp [Edge.boundary, e.head_ne_tail, e.head_ne_tail.symm]

theorem Face.boundary_eq_zero (h : ¬e.vertices ⊆ f.vertices) : f.boundary p e = 0 := by
  have zero (v i) (hv : v ∈ f.vertices ∧ shift v i ∈ f.vertices) : arrow p v i e = 0 :=
    ite_eq_right (by rintro ⟨rfl, rfl⟩; exact h (Edge.subset_iff.2 hv))
  rw [Face.boundary, square, Pi.sub_apply, Pi.sub_apply, Pi.add_apply, zero, zero, zero, zero] <;>
    simp [Face.vertices, shift_comm f.corner f.j]

/-- Up to its sign, the loop around a square is the boundary of a face. -/
theorem exists_face_square (p : ℕ) {i j : Fin 3} (ne : i ≠ j) (hi : (v i : ℕ) < m) (hj : (v j : ℕ) < m) :
    ∃ f : Face m, f.vertices = {v, shift v i, shift v j, shift (shift v i) j} ∧
      (square p v i j = f.boundary p ∨ square p v i j = -f.boundary p) := by
  rcases lt_or_gt_of_ne ne with lt | lt
  · exact ⟨⟨v, i, j, lt, hi, hj⟩, rfl, .inl rfl⟩
  · refine ⟨⟨v, j, i, lt, hj, hi⟩, ?_, .inr ?_⟩
    · rw [Face.vertices, shift_comm v j i, insert_comm (shift v j)]
    · simp only [square, Face.boundary]; abel

/-- Every edge occurs in the boundary of a face. -/
theorem Edge.exists_face (p : ℕ) [Fact (1 < p)] (e : Edge m) :
    ∃ f : Face m, e.vertices ⊆ f.vertices ∧ f.boundary p e ≠ 0 := by
  obtain ⟨v, i, inside⟩ := e
  have : NeZero m := ⟨by omega⟩
  obtain ⟨j, ne⟩ : ∃ j, i ≠ j := ⟨i + 1, by omega⟩
  obtain ⟨u, hj, side⟩ := exists_tail v j
  have hi : (u i : ℕ) < m := by rcases side with rfl | rfl <;> simpa only [shift_of_ne _ ne] using inside
  obtain ⟨f, vertices, sign⟩ := exists_face_square p ne hi hj
  have occurs : square p u i j ⟨v, i, inside⟩ ≠ 0 := by
    rcases side with rfl | rfl <;> simp [square, arrow, ne, shift_ne_self hj, (shift_ne_self hj).symm]
  refine ⟨f, ?_, by rcases sign with h | h <;> simpa [h] using occurs⟩
  rcases side with rfl | rfl <;> simp [Edge.subset_iff, Edge.head, vertices, shift_comm _ j i]

end
end Choiceless
