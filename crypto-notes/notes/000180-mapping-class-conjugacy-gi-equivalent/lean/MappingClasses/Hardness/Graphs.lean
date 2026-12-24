import MappingClasses.Definitions

/-!
# The matrix of a graph

The two graphs need not have equally many vertices, so we pad their adjacency matrices to a common size, and mark the
true vertices on the diagonal. The marks also force the rows and the columns to be permuted in the same way.
-/

noncomputable section

namespace MappingClasses.Hardness

open Equiv

/-- The numbers of twists about the tubes: eight for a vertex, seven for an edge, and six otherwise. -/
def graphMatrix (G : GraphCode) (n : ℕ) (e : Fin n × Fin n) : ℕ :=
  if e.1 = e.2 ∧ e.1 < G.1 then 8
  else if ∃ u v : Fin G.1, u.val = e.1 ∧ v.val = e.2 ∧ (G.2 u v ∨ G.2 v u) then 7 else 6

variable {G H : GraphCode} {n : ℕ}

theorem graphMatrix_bounds (e : Fin n × Fin n) : 6 ≤ graphMatrix G n e ∧ graphMatrix G n e ≤ 8 := by
  unfold graphMatrix
  split_ifs <;> omega

private theorem graphMatrix_eq_eight {i j : Fin n} : graphMatrix G n (i, j) = 8 ↔ i = j ∧ i < G.1 := by
  unfold graphMatrix
  split_ifs with h
  exacts [iff_of_true rfl h, iff_of_false (by omega) h, iff_of_false (by omega) h]

open Classical in
private theorem graphMatrix_castLE (le : G.1 ≤ n) (u v : Fin G.1) :
    graphMatrix G n (u.castLE le, v.castLE le) = if u = v then 8 else if G.graph.Adj u v then 7 else 6 := by
  by_cases eq : u = v <;> simp [graphMatrix, GraphCode.graph, Fin.val_inj, eq]

private theorem graphMatrix_of_le {i j : Fin n} (outside : G.1 ≤ i ∨ G.1 ≤ j) : graphMatrix G n (i, j) = 6 := by
  rw [graphMatrix, ite_eq_right (by grind), ite_eq_right (by grind)]

/-- The matrices of isomorphic graphs differ by one permutation, applied to both rows and columns. -/
theorem exists_perm_of_isomorphic (le : G.1 ≤ n) (le' : H.1 ≤ n) (iso : Isomorphic G H) :
    ∃ σ : Perm (Fin n), ∀ i j, graphMatrix H n (σ i, σ j) = graphMatrix G n (i, j) := by
  obtain ⟨π⟩ := iso
  obtain ⟨σ, eq⟩ := Perm.exists_extending_pair (Fin.castLE le) (fun u => (π u).castLE le') (Fin.castLE_injective le)
    ((Fin.castLE_injective le').comp π.injective)
  have outside (i : Fin n) (h : G.1 ≤ i) : H.1 ≤ σ i := le_of_not_gt fun lt => by
    have : (π.symm ⟨σ i, lt⟩).castLE le = i := σ.injective (by simp [eq])
    exact h.not_gt (this ▸ Fin.is_lt (π.symm _))
  refine ⟨σ, fun i j => ?_⟩
  by_cases padding : G.1 ≤ i ∨ G.1 ≤ j
  · rw [graphMatrix_of_le padding, graphMatrix_of_le (padding.imp (outside i) (outside j))]
  obtain ⟨u, rfl⟩ : ∃ u : Fin G.1, u.castLE le = i := ⟨⟨i, by omega⟩, rfl⟩
  obtain ⟨v, rfl⟩ : ∃ v : Fin G.1, v.castLE le = j := ⟨⟨j, by omega⟩, rfl⟩
  rw [eq, eq, graphMatrix_castLE, graphMatrix_castLE, π.map_rel_iff]
  simp only [π.injective.eq_iff]

/-- If the matrices differ by any permutations of the rows and of the columns, then the graphs are isomorphic. -/
theorem isomorphic_of_perm (le : G.1 ≤ n) (le' : H.1 ≤ n) {σ τ : Perm (Fin n)}
    (same : ∀ i j, graphMatrix G n (σ i, τ j) = graphMatrix H n (i, j)) : Isomorphic G H := by
  have marks (i j : Fin n) : σ i = τ j ∧ σ i < G.1 ↔ i = j ∧ i < H.1 := by
    rw [← graphMatrix_eq_eight, same, graphMatrix_eq_eight]
  have vertex (u : Fin H.1) : ∃ v : Fin G.1, σ (u.castLE le') = v.castLE le ∧ τ (u.castLE le') = v.castLE le :=
    have h := (marks (u.castLE le') _).2 ⟨rfl, u.is_lt⟩
    ⟨⟨_, h.2⟩, rfl, h.1.symm⟩
  choose π row column using vertex
  have entries (u v : Fin H.1) : (π u = π v ↔ u = v) ∧ (G.graph.Adj (π u) (π v) ↔ H.graph.Adj u v) := by
    have h := same (u.castLE le') (v.castLE le')
    rw [row, column, graphMatrix_castLE, graphMatrix_castLE] at h
    have := G.graph.irrefl (v := π u)
    have := H.graph.irrefl (v := u)
    grind
  have onto (v : Fin G.1) : ∃ u, π u = v := by
    have lt := ((marks (σ.symm (v.castLE le)) (τ.symm (v.castLE le))).1 (by simp)).2
    exact ⟨⟨_, lt⟩, Fin.castLE_injective le ((row _).symm.trans (σ.apply_symm_apply _))⟩
  exact ⟨RelIso.symm ⟨.ofBijective π ⟨fun u v => (entries u v).1.1, onto⟩, (entries _ _).2⟩⟩

end MappingClasses.Hardness
