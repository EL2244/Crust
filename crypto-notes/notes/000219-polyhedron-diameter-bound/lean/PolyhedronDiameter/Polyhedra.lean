import PolyhedronDiameter.DistanceLayers
import PolyhedronDiameter.Polyhedra.Facets
import PolyhedronDiameter.Polyhedra.Simplex

/-!
# A polyhedron gives a layer system (Lemma 9.2)

A vertex may lie on more than `d` facets. To keep the rank at `d`, it is labeled only by the independent sets of
inequalities that are tight at it.
-/

noncomputable section
namespace PolyhedronDiameter
open Finset Module

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : Set E} {n : ℕ}

namespace Inequalities
variable [Fintype V] (I : Inequalities Q V) {T : Finset V} {v : E}

/-- The sets of inequalities that are tight at `v` and *independent*, in that each of them takes away a dimension. -/
def independentAt (v : E) : Family V := {T ∈ (I.tight v).powerset | finrank ℝ (I.along T) + #T = dim Q}

variable [FiniteDimensional ℝ E] [DecidableEq V]

theorem mem_independentAt : T ∈ I.independentAt v ↔ T ⊆ I.tight v ∧ finrank ℝ (I.along T) + #T ≤ dim Q := by
  rw [independentAt, mem_filter, mem_powerset]
  exact and_congr_right' ⟨le_of_eq, fun le => le.antisymm (I.dim_le T)⟩

theorem isComplex_independentAt (v : E) : IsComplex (I.independentAt v) where
  empty_mem := I.mem_independentAt.2 ⟨empty_subset _, by rw [along_empty]; rfl⟩
  isLowerSet T S le hT := by
    obtain ⟨tight, independent⟩ := I.mem_independentAt.1 hT
    have rest := I.finrank_along_le (T \ S) S
    rw [sdiff_union_of_subset le] at rest
    have := card_sdiff_add_card_eq_card le
    exact I.mem_independentAt.2 ⟨le.trans tight, by omega⟩

/-- At a vertex, an independent set can be extended for as long as it leaves a direction to move in. -/
theorem along_eq_bot_of_maximal (hv : v ∈ vertices Q) (maximal : Maximal (· ∈ I.independentAt v) T) : I.along T = ⊥ := by
  obtain ⟨tight, independent⟩ := I.mem_independentAt.1 maximal.1
  refine (Submodule.eq_bot_iff _).2 fun e he => by_contra fun ne => ?_
  obtain ⟨x, hx, blocks⟩ := I.exists_tight_ne_zero hv (I.mem_along.1 he).1 ne
  have lower := I.finrank_along_lt he blocks
  have larger := card_insert_le x T
  have same := maximal.eq_of_ge (I.mem_independentAt.2 ⟨insert_subset hx tight, by omega⟩) (subset_insert x T)
  exact blocks ((I.mem_along.1 he).2 x (insert_eq_self.1 same))

theorem isLabeling : IsLabeling (graph Q) (dim Q) fun v => I.independentAt v.1 where
  isComplex v := I.isComplex_independentAt v
  rank _ _ hT := (Nat.le_add_left _ _).trans (I.mem_independentAt.1 hT).2
  connected hu hv := by
    simp only [mem_independentAt] at hu hv ⊢
    exact (I.exists_walk hu.1 hv.1).imp fun _ tight w hw => ⟨tight w hw, hu.2⟩
  determines {_ u v} hu hv := Subtype.ext <| I.eq_of_along_eq_bot (I.along_eq_bot_of_maximal u.2 hu)
    ⟨exposedPoints_subset u.2, (I.mem_independentAt.1 hu.1).1⟩ ⟨exposedPoints_subset v.2, (I.mem_independentAt.1 hv.1).1⟩

end Inequalities

variable [FiniteDimensional ℝ E]

/-- Lemma 9.2 for one polyhedron. -/
theorem IsPolyhedron.ediam_lt (hQ : IsPolyhedron Q) (few : (facets Q).encard ≤ n) : (graph Q).ediam < F (dim Q) n := by
  classical
  obtain ⟨V, _, I, few⟩ := hQ.exists_inequalities few
  exact I.isLabeling.ediam_lt few

/-- A pointed polyhedron of dimension `d` has at least `d` facets. -/
theorem IsPolyhedron.dim_le (hQ : IsPolyhedron Q) (few : (facets Q).encard ≤ n) {v : E} (hv : v ∈ vertices Q) :
    dim Q ≤ n := by
  classical
  obtain ⟨V, _, I, few⟩ := hQ.exists_inequalities few
  have := I.dim_le (I.tight v)
  rw [(I.mem_vertices.1 hv).2, finrank_bot, zero_add] at this
  exact this.trans ((card_le_univ _).trans few)

/-- **Lemma 9.2.** -/
theorem polyhedron_bound : PolyhedronBound := fun d n =>
  iSup_lt_F fun _ => iSup_lt_F fun _ => iSup_lt_F fun ⟨hQ, _, dimension, few⟩ => dimension ▸ hQ.ediam_lt few

end PolyhedronDiameter
