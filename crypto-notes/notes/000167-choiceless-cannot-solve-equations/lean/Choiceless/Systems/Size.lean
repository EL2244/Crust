import Choiceless.Systems.Equations
/-! The systems have size `Θ(m³)`, and at most six unknowns in an equation. -/
namespace Choiceless
open Finset
noncomputable section

variable {p m : ℕ} [NeZero p]

theorem card_local_le {σ : Finset (Vertex m)} {a b : ℕ} (faces : Fintype.card {f : Face m // σ ⊆ f.vertices} ≤ a)
    (edges : Fintype.card {e : Edge m // σ ⊆ e.vertices} ≤ b) : Fintype.card (Local p σ) ≤ p ^ (a + b) := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, ZMod.card, ← pow_add]
  exact Nat.pow_le_pow_right (NeZero.pos p) (Nat.add_le_add faces edges)

theorem card_local_edge (e : Edge m) : Fintype.card (Local p e.vertices) ≤ p ^ 5 :=
  card_local_le (card_faces_at_edge e) <| Fintype.card_le_one_iff.2 fun a b =>
    Subtype.ext ((Edge.eq_of_subset a.2).symm.trans (Edge.eq_of_subset b.2))

theorem card_local_vertex (v : Vertex m) : Fintype.card (Local p {v}) ≤ p ^ 18 :=
  card_local_le (card_faces_at_vertex v) (card_edges_at_vertex v)

theorem card_vertex : Fintype.card (Vertex m) = (m + 1) ^ 3 := by simp

theorem card_edge_le : Fintype.card (Edge m) ≤ (m + 1) ^ 3 * 3 :=
  (Fintype.card_le_of_injective (fun e : Edge m => (e.tail, e.dir)) fun _ _ h => by
    simpa [Edge.ext_iff] using h).trans (by simp)

theorem le_card_atoms : m ^ 3 ≤ Fintype.card (Unknown p m ⊕ Equation p m) :=
  calc m ^ 3 ≤ Fintype.card (Vertex m) := card_vertex ▸ Nat.pow_le_pow_left m.le_succ 3
    _ ≤ _ := Fintype.card_le_of_injective (fun v => .inr ⟨v, 0⟩) fun _ _ h => congrArg Sigma.fst (Sum.inr.inj h)

theorem card_atoms_le [NeZero m] : Fintype.card (Unknown p m ⊕ Equation p m) ≤ 32 * p ^ 18 * m ^ 3 :=
  calc Fintype.card (Unknown p m ⊕ Equation p m)
    _ ≤ ∑ _e : Edge m, p ^ 5 + ∑ _v : Vertex m, p ^ 18 := by
      rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_sigma]
      gcongr
      exacts [card_local_edge _, card_local_vertex _]
    _ = Fintype.card (Edge m) * p ^ 5 + (m + 1) ^ 3 * p ^ 18 := by simp
    _ ≤ (m + m) ^ 3 * 3 * p ^ 18 + (m + m) ^ 3 * p ^ 18 := by
      grw [card_edge_le]
      gcongr <;> simp [NeZero.one_le, NeZero.pos]
    _ = 32 * p ^ 18 * m ^ 3 := by ring

theorem six_unknowns (c : C₀ p m) (q : Equation p m) : {u | (system c).coeff q u ≠ 0}.ncard ≤ 6 := by
  obtain ⟨v, x⟩ := q
  obtain ⟨r, z, rfl⟩ := restrict_surjective x
  let unknowns : Finset (Unknown p m) := univ.image fun e : {e : Edge m // {v} ⊆ e.vertices} => ⟨e.1, restrict _ r z⟩
  refine (Set.ncard_le_ncard (t := unknowns) ?_).trans
    ((Set.ncard_coe_finset _).trans_le (card_image_le.trans (card_edges_at_vertex v)))
  rintro ⟨e, y⟩ (h : _ ≠ _)
  rw [coeff_restrict] at h
  obtain ⟨rfl : y = restrict e.vertices r z, occurs⟩ := ite_ne_right_iff.1 h
  exact mem_image.2 ⟨⟨e, singleton_subset_iff.2 (not_imp_comm.1 Edge.boundary_eq_zero occurs)⟩, mem_univ _, rfl⟩

end
end Choiceless
