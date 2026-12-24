import MappingClasses.Closed.Pieces.FindCanonical
import MappingClasses.Closed.Pieces.Dissect

/-!
# Reducible classes of closed surfaces (Section 8.5)

For a class of infinite order, one curve with a finite orbit gives the canonical system. After cutting along it, all
pieces are punctured surfaces, and Sections 7.3 to 7.5 apply without change.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv Triangulation

/-- Given a curve with a finite orbit, one can find the dissection along the canonical system. -/
theorem canFind_closedDissection : CanFind (fun ((T, f, γ) : Triangulation × Lift × Lift) => T.ClosedReduces f.1 γ.1)
    fun (T, f, _) (D : Dissection) => D.ClosedDissects T (T.closedCrs f.1) f.1 ∧ D.IsCanonical T.genus := by
  refine canFind_canonicalArc.bind ⟨fun ((T, f, _), M, a, β, β') => canFind_closedDissects.run (T, f, a, β :: β' :: M),
    by polytime, fun ((T, f, _), M, a, β, β') ⟨⟨closed, hf, _, _, _⟩, ha, mem, others, hβ, hβ'⟩ => ?_⟩
  have hW := isWallSystem_closedCrs hf
  have all : T.curves (β :: β' :: M) = T.curvesOver (T.closedCrs f.1) a := by
    rw [show β :: β' :: M = [β, β'] ++ M from rfl, curves_append, others,
      show T.curves [β, β'] = T.pushOffs a by simp [curves, pushOffs, saturate, hβ, hβ']]
    exact Set.union_sdiff_cancel (hW.pushOffs_subset ha mem)
  have spec := canFind_closedDissects.spec (T, f, a, β :: β' :: M)
  simp only [all, hW.image_curvesOver ha mem] at spec
  obtain ⟨dissects, betti⟩ :=
    spec ⟨closed, hf, ha, hW.isCurveSystem ha, hW.pushOffs_subset ha mem, act_mem_closedCrs hf⟩
  exact ⟨dissects, dissects.valid, dissects.types,
    (Nat.add_le_add_right ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _)) 2).trans betti⟩

/-- **Lemmas 8.5(d) and 7.7.** Given two closed classes of infinite order, and for each a curve with a finite orbit, one
can find dissections that match exactly when the classes are conjugate. -/
theorem canFind_closedDissections : CanFind
    (fun (((T, f, γ), (T', f', γ')) : (Triangulation × Lift × Lift) × Triangulation × Lift × Lift) =>
      T.ClosedReduces f.1 γ.1 ∧ T'.ClosedReduces f'.1 γ'.1)
    fun ((T, f, _), (T', f', _)) (D : Dissection × Dissection) => D.1.IsCanonical T.genus ∧ D.2.IsCanonical T'.genus ∧
      ((∃ ψ, ClosedConjugates T T' ψ f.1 f'.1) ↔ D.1.Matches D.2) := by
  refine ⟨fun (x, x') => (canFind_closedDissection.run x, canFind_closedDissection.run x'), by polytime,
    fun (x, x') h => ?_⟩
  obtain ⟨dissects, canonical⟩ := canFind_closedDissection.spec x h.1
  obtain ⟨dissects', canonical'⟩ := canFind_closedDissection.spec x' h.2
  exact ⟨canonical, canonical', exists_closedConjugates_iff_matches dissects dissects'⟩

end MappingClasses
