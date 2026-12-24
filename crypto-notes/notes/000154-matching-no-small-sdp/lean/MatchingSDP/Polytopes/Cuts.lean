import MatchingSDP.Matching.Partners
import MatchingSDP.Polytopes.Faces

/-! # From cuts to correlations, and from correlations to stable sets -/

namespace MatchingSDP

open Classical

variable {l n r : ℕ}

/-- The face of `CORₙ` on which `X i j = 0` for all edges `ij` of `G`, projected to the diagonal, is `STAB(G)`. -/
theorem HasFormulation.stableSet_of_correlations (h : HasFormulation (correlationPolytope n) r)
    (G : SimpleGraph (Fin n)) : HasFormulation (stableSetPolytope G) r := by
  have face := h.face (fun p : {p : Fin n × Fin n // G.Adj p.1 p.2} => -.proj p.1) 0
    fun S _ p => neg_nonpos.2 (incidence_nonneg S p)
  simp only [LinearMap.neg_apply, LinearMap.proj_apply, neg_eq_zero] at face
  have stable (U : Set (Fin n)) :
      G.IsIndepSet U ↔ ∀ p : {p : Fin n × Fin n // G.Adj p.1 p.2}, incidence (U ×ˢ U) p = 0 := by
    simp only [SimpleGraph.IsIndepSet, Set.Pairwise, Subtype.forall, Prod.forall, incidence_apply, Set.mem_prod]
    grind [G.irrefl]
  have diagonal (U : Set (Fin n)) : (fun i => (i, i)) ⁻¹' U ×ˢ U = U := Set.ext fun _ => and_self_iff
  rw [stableSetPolytope]
  convert face.project fun i => (i, i) using 2
  refine Set.ext fun U => ⟨fun hU => ⟨_, ⟨⟨U, rfl⟩, (stable U).1 hU⟩, diagonal U⟩, ?_⟩
  rintro ⟨_, ⟨⟨U, rfl⟩, hU⟩, rfl⟩
  exact (diagonal U).symm ▸ (stable U).2 hU

/-- `COR_l` is a linear image of `CUTₙ` if `l < n`. Fix an extra vertex `o`. A cut `x` separates both `i` and `j` from
`o` if `(x o i + x o j - x i j) / 2` is 1, and otherwise this number is 0. -/
theorem HasFormulation.correlation_of_cuts (h : HasFormulation (cutPolytope n) r) (lt : l < n) :
    HasFormulation (correlationPolytope l) r := by
  obtain ⟨g, o, extra⟩ : ∃ (g : Fin l ↪ Fin n) (o : Fin n), ∀ i, g i ≠ o :=
    ⟨Fin.castLEEmb lt.le, ⟨l, lt⟩, fun i => Fin.ne_of_val_ne i.2.ne⟩
  let far (C : Set (Sym2 (Fin n))) : Set (Fin l) := {i | s(o, g i) ∈ C}
  have image := h.map (fun C => far C ×ˢ far C)
    (fun p => (2⁻¹ : ℝ) • (total {s(o, g p.1)} + total {s(o, g p.2)} - total {s(g p.1, g p.2)})) <| by
      rintro _ ⟨U, rfl⟩ ⟨i, j⟩
      by_cases o ∈ U <;> by_cases g i ∈ U <;> by_cases g j ∈ U <;> simp [incidence_apply, far, mem_cut, *] <;> norm_num
  rw [correlationPolytope]
  convert image using 2
  refine Set.ext fun S => ⟨?_, fun ⟨C, _, eq⟩ => ⟨_, eq.symm⟩⟩
  rintro ⟨U, rfl⟩
  have : far (cut (U.toFinset.map g)) = U := by simp [far, mem_cut, extra]
  exact ⟨_, ⟨_, rfl⟩, congrArg (fun U => U ×ˢ U) this⟩

end MatchingSDP
