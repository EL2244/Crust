import RelationGap.Complex
import RelationGap.Tower
import RelationGap.Group
import RelationGap.Gap
import RelationGap.Background.Homology.HomotopyInvariance

/-!
# Section 7: the theorems

Theorem 1.2 needs no topology, and is in `Gap.lean`.
-/

open scoped ContinuousMap

namespace RelationGap

/-- **Theorem 1.3.** The element a has order two. The tower would put it in a finitely generated perfect subgroup, and G
has none but the trivial one. -/
theorem obstruction : Obstruction := by
  rintro Y hY acyclic ⟨-, y, ⟨e⟩⟩
  have order : orderOf (F.a : G) = 2 := shape_of_G.2.2
  obtain ⟨P, fg, perfect, mem⟩ := howies_tower Y hY acyclic y (e.symm F.a) ((e.symm.orderOf_eq _).trans order)
  have trivial : P.map e.toMonoidHom = ⊥ := perfect_subgroups.1 _ (fg_map fg _) (.map _)
  have : (F.a : G) = 1 := Subgroup.mem_bot.1 (trivial ▸ ⟨_, mem, e.apply_symm_apply _⟩)
  simp [this] at order

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem HasHomologyOfCircle.almostAcyclic (h : HasHomologyOfCircle X) (connected : PathConnectedSpace X) :
    AlmostAcyclic X :=
  have ⟨_, ⟨e⟩, higher⟩ := h
  ⟨connected, higher 2 le_rfl, e.injective.isAddTorsionFree e.toAddMonoidHom⟩

theorem HasHomologyOfCircle.of_homotopyEquiv (e : X ≃ₕ Y) (h : HasHomologyOfCircle X) : HasHomologyOfCircle Y :=
  have iso (n) := (homology_equiv_of_homotopyEquiv e.symm n).some
  ⟨h.1.map (iso 0).trans, h.2.1.map (iso 1).trans, fun n hn => have := h.2.2 n hn; (iso n).injective.subsingleton⟩

/-- No complex grants all three wishes. -/
theorem not_all_three (Y : CWSpace) (group : HasFundamentalGroup Y G) (circle : HasHomologyOfCircle Y) : ¬ Y.DimLE 2 :=
  fun dim => obstruction Y dim (circle.almostAcyclic group.1) group

/-- **Theorem 1.1.** Take the presentation complex, and fill in the sphere of the circular proof. A 2-complex homotopy
equivalent to the result would grant all three wishes. -/
theorem d2_counterexample : D2Counterexample := by
  obtain ⟨K⟩ := nonempty_presentationComplex relator
  obtain ⟨sphere⟩ := K.nonempty_cancellingSphere
  obtain ⟨Q⟩ := nonempty_filling K sphere.σ sphere.closed
  refine ⟨Q.X, Q.isFinite, Q.dimLE, Q.hasFundamentalGroup, Q.satisfiesD2, fun Y dim => ⟨fun e => ?_⟩, ?_,
    Q.hasHomologyOfCircle⟩
  · exact not_all_three Y (Q.hasFundamentalGroup.of_homotopyEquiv e) (Q.hasHomologyOfCircle.of_homotopyEquiv e) dim
  · rw [Q.card_cells, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]; rfl

theorem three_wishes : ThreeWishes := by
  obtain ⟨K⟩ := nonempty_presentationComplex relator
  obtain ⟨L⟩ := nonempty_presentationComplex firstFour
  obtain ⟨X, finite, -, group, -, -, -, circle⟩ := d2_counterexample
  exact ⟨⟨K.K, K.isFinite, K.spells.hasFundamentalGroup K.dimLE, K.dimLE⟩,
    ⟨L.K, L.isFinite, L.spells.hasFundamentalGroup L.dimLE, L.hasHomologyOfCircle, L.dimLE⟩,
    ⟨X, finite, group, circle⟩, fun ⟨Y, group, circle, dim⟩ => not_all_three Y group circle dim⟩

end RelationGap
