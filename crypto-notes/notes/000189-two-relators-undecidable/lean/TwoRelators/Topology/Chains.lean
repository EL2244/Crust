import TwoRelators.Topology.Faces

/-!
# Simplicial chains

The boundary operator has the familiar values on vertices, edges and triangles, and has square zero.
-/

namespace TwoRelators

open Finsupp (single supported)

variable {K : FiniteComplex} {u v w : ℕ} {s : Finset ℕ} {c : Chain}

theorem single_mem_chains (hs : s ∈ K.faces) : single s 1 ∈ K.chains := Finsupp.single_mem_supported ℤ 1 (.inr hs)

/-- To see where a linear map takes a chain, it is enough to look at the simplices of the chain. -/
theorem map_mem_of_mem_supported {M : Type} [AddCommMonoid M] [Module ℤ M] {S : Set (Finset ℕ)} {N : Submodule ℤ M}
    (f : Chain →ₗ[ℤ] M) (hc : c ∈ supported ℤ ℤ S) (h : ∀ s ∈ S, f (single s 1) ∈ N) : f c ∈ N := by
  rw [Finsupp.supported_eq_span_single] at hc
  exact (Submodule.span_le (p := N.comap f)).2 (Set.image_subset_iff.2 h) hc

theorem boundary_single (s : Finset ℕ) (m : ℤ) :
    boundary (single s m) = ∑ v ∈ s, single (s.erase v) ((-1) ^ (s.filter (· < v)).card * m) := by
  simp only [boundary, Finsupp.linearCombination_single, Finset.smul_sum, Finsupp.smul_single, smul_eq_mul, mul_comm]

/-- A simplex occurs in a boundary only as a face of a larger simplex. -/
theorem exists_coface (hc : c ∈ K.chains) (h : boundary c s ≠ 0) : ∃ t ∈ K.faces, s ⊆ t ∧ t.card = s.card + 1 := by
  contrapose! h
  refine map_mem_of_mem_supported (N := ⊥) (Finsupp.lapply s ∘ₗ boundary) hc fun t ht => ?_
  show boundary (single t 1) s = 0
  rw [boundary_single, Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun v hv => Finsupp.single_eq_of_ne fun e =>
    h t (ht.resolve_left (Finset.ne_empty_of_mem hv)) (e ▸ t.erase_subset v) (e ▸ (Finset.card_erase_add_one hv).symm)

theorem boundary_apply_eq_zero (hc : c ∈ K.chains) (h : ∀ t ∈ K.faces, t.card ≤ s.card) : boundary c s = 0 :=
  by_contra fun ne => have ⟨t, ht, _, card⟩ := exists_coface hc ne; (h t ht).not_gt (by omega)

/-! ## Dimensions up to two -/

theorem boundary_empty (m : ℤ) : boundary (single ∅ m) = 0 := by simp [boundary_single]

theorem boundary_vertex (v : ℕ) (m : ℤ) : boundary (single {v} m) = single ∅ m := by
  simp [boundary_single, Finset.filter_singleton, -Finsupp.single_mul]

theorem boundary_edge (h : u < v) (m : ℤ) : boundary (single {u, v} m) = single {v} m - single {u} m := by
  simp [boundary_single, Finset.filter_insert, Finset.filter_singleton, Finset.erase_insert_of_ne, h, h.ne, h.asymm,
    sub_eq_add_neg, -Finsupp.single_mul]

theorem boundary_triangle (h : u < v) (h' : v < w) (m : ℤ) :
    boundary (single {u, v, w} m) = single {v, w} m - single {u, w} m + single {u, v} m := by
  have h'' := h.trans h'
  simp [boundary_single, Finset.filter_insert, Finset.filter_singleton, Finset.erase_insert_of_ne, h, h.ne, h.asymm, h',
    h'.ne, h'.asymm, h'', h''.ne, h''.asymm, sub_eq_add_neg, add_assoc, -Finsupp.single_mul]

/-- A face of dimension at most two is a vertex, an edge or a triangle. -/
theorem face_cases (hs : s ∈ K.faces) (h : s.card ≤ 3) :
    (∃ v, s = {v}) ∨ (∃ u v, u < v ∧ s = {u, v}) ∨ ∃ u v w, u < v ∧ v < w ∧ s = {u, v, w} := by
  refine Or.resolve_left ?_ (nonempty_of_mem_faces hs).ne_empty
  clear hs
  induction s using Finset.induction_on_min with
  | empty => exact .inl rfl
  | insert u s least ih =>
    rw [Finset.card_insert_of_notMem fun hu => (least u hu).false] at h
    obtain rfl | ⟨v, rfl⟩ | ⟨v, w, hvw, rfl⟩ | ⟨v, w, x, hvw, hwx, rfl⟩ := ih (by omega)
    · exact .inr (.inl ⟨u, rfl⟩)
    · exact .inr (.inr (.inl ⟨u, v, least v (by simp), rfl⟩))
    · exact .inr (.inr (.inr ⟨u, v, w, least v (by simp), hvw, rfl⟩))
    · simp [hvw.ne, hwx.ne, (hvw.trans hwx).ne] at h

/-! ## The boundary of a boundary -/

/-- Two vertices can be removed in either order, and the two orders give opposite signs. -/
private theorem sign_swap (hu : u ∈ s) (h : u < v) (m : ℤ) :
    (-1) ^ ((s.erase u).filter (· < v)).card * ((-1) ^ (s.filter (· < u)).card * m) +
      (-1) ^ ((s.erase v).filter (· < u)).card * ((-1) ^ (s.filter (· < v)).card * m) = 0 := by
  rw [Finset.filter_erase, Finset.filter_erase, Finset.erase_eq_of_notMem (a := v) (by simp [h.asymm]),
    ← Finset.card_erase_add_one (a := u) (s := s.filter (· < v)) (by simp [hu, h])]
  ring

@[simp] theorem boundary_boundary (c : Chain) : boundary (boundary c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp [hc, hd]
  | single s m =>
    rw [boundary_single, map_sum]
    simp only [boundary_single, Finset.sum_sigma']
    refine Finset.sum_involution (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ fun _ _ => rfl <;>
      simp only [Sigma.forall, Finset.mem_sigma, Finset.mem_erase] <;> rintro u v ⟨hu, hne, hv⟩
    · rw [Finset.erase_right_comm (a := v), ← Finsupp.single_add, Finsupp.single_eq_zero]
      obtain h | h := Nat.lt_or_gt_of_ne hne
      · rw [add_comm, sign_swap hv h]
      · rw [sign_swap hu h]
    · simp [hne]
    · exact ⟨hv, hne.symm, hu⟩

end TwoRelators
