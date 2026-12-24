import RelationGap.Complex.Sphere
import RelationGap.Complex.LookingFlat
import RelationGap.Background.Cells.FillingASphere
import RelationGap.Background.Covers.Universal
import RelationGap.Background.Hurewicz

/-!
# Section 4: the 3-complex

Let K be the presentation complex of G, and let σ be the sphere of `Complex/Sphere.lean`. The complex X is K with σ filled
in by a 3-cell. This cell is a cube: one face, the *lid*, is attached along σ, and the other five, the *box*, go to the
vertex. In every cover of X, the lifts of the 3-cell cancel the lifts of the fifth 2-cell. So X looks like its
two-dimensional subcomplex L to homology. Hence it satisfies D(2) and has the homology of a circle.
-/

noncomputable section

open Set

namespace RelationGap

/-- The 2-skeleton is built in two steps: first L, and then the fifth 2-cell. -/
theorem CWSpace.Spells.attachment_L {Y : CWSpace} (P : Y.Spells relator) :
    Attachment (Y.below 2) P.L (fun j : Fin 4 => Y.map (P.twoCell j.castSucc)) ∧
    Attachment P.L (Y.below 3) fun _ : Unit => Y.map (P.twoCell 4) :=
  P.attachment_two.split Fin.castSucc (fun _ => 4) (by decide)

/-- A complex that looks like the complex of the first four relators, and whose fundamental group has abelianization ℤ, has
the homology of a circle. This applies to both L and X. -/
theorem CWSpace.LooksLike.hasHomologyOfCircle {Y : CWSpace} {L : Set Y} {J Γ : Type} [Group Γ] {r : J → F}
    (h : Y.LooksLike L) (P : Y.Spells r) (e : Fin 4 → J) (he : (fun j => r (e j)) = firstFour)
    (hL : Attachment (Y.below 2) L fun j => Y.map (P.twoCell (e j))) (hπ : HasFundamentalGroup Y Γ)
    (hΓ : Nonempty (Abelianization Γ ≃* Multiplicative ℤ)) : HasHomologyOfCircle Y := by
  refine ⟨hπ.homology_zero, hπ.homology_one.map (·.trans hΓ.some.toAdditiveLeft), fun n hn => ?_⟩
  obtain rfl | hn := hn.eq_or_lt
  · exact h.homology_two P hL (he ▸ firstFour_independent)
  · exact h.homology_cover hL isCoveringMap_id hn

namespace Filling

variable {P : PresentationComplex relator} {S : P.CancellingSphere} (Q : Filling P S.σ)

/-- The fifth 2-cell is a patch on the lid of the 3-cell. -/
theorem ball_comp_patch (e : Q.X.Cell 3) :
    (Q.X.map e).comp (Disc.lid.comp S.patch) = Q.X.map (Q.spells.twoCell 4) := by
  rw [Q.map_twoCell, ← S.comp_patch]
  ext x
  exact Q.map_lid e _

/-- In a cover of X, the boundary of a lift of the 3-cell is its patch, relative to L. -/
theorem boundary_ball {E : Type} [TopologicalSpace E] {p : C(E, Q.X)} (hp : IsCoveringMap p) {cube : Chain (Disc 3) 3}
    (hcube : boundary cube - Chain.map Disc.lid Disc.square ∈ chainsIn (Disc.box 2) 2)
    (τ : LiftedCell p (Q.X.map (n := 3))) :
    boundary (Chain.map τ.map cube) - Chain.map (τ.map.comp (Disc.lid.comp S.patch)) Disc.square ∈
      relBoundaries (p ⁻¹' Q.X.below 3) (p ⁻¹' Q.spells.L) 2 := by
  have hτ (x) : p (τ.map x) = Q.X.map τ.cell x := DFunLike.congr_fun τ.proj x
  -- The box of the 3-cell goes to the vertex.
  have box := map_mem_chainsIn (f := τ.map) (A' := p ⁻¹' Q.spells.L)
    (fun x hx => .inl (by rw [hτ, Q.map_box _ x hx]; exact Q.incl_mem _ _ (P.incl_mem _))) hcube
  -- Its lid is a lift of σ to the part of the cover over K.
  obtain ⟨E', _, p', f, hp', comm, hf⟩ := hp.exists_pullback Q.incl
  have hpf (e) : p (f e) = Q.incl (p' e) := DFunLike.congr_fun comm e
  obtain ⟨e, he, hfe⟩ := hf (S.σ 0) (τ.map (Disc.lid 0)) (by rw [hτ, Q.map_lid])
  obtain ⟨σ', hσ', rfl⟩ := hp'.exists_lift S.σ 0 e he
  have hlid : f.comp σ' = τ.map.comp Disc.lid :=
    hp.lift_unique (by ext x; simp [hpf, hτ, Q.map_lid, ← p'.comp_apply σ', hσ']) 0 hfe
  have lid := map_mem_relBoundaries (f := f) (B' := p ⁻¹' Q.X.below 3) (A' := p ⁻¹' Q.spells.L)
    (fun e _ => by rw [mem_preimage, hpf]; exact Q.incl_mem _ _ (P.dimLE.below_eq_univ ▸ mem_univ _))
    (fun e he => by
      rw [mem_preimage, hpf]
      refine Or.imp (Q.incl_mem _ _) (fun h => ?_) he
      obtain ⟨j, x, hx⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨j, x, by rw [Q.map_twoCell, ← hx]; rfl⟩)
    (S.homologous hp' σ' hσ')
  refine mem_of_rearrange (add_mem (chainsIn_le_relBoundaries box) lid) ?_
  simp only [map_sub, boundary_map, Chain.map_map, ← ContinuousMap.comp_assoc, hlid]
  abel

/-- **Lemma 4.1.** Every cover of X has the same homology as its part over L. -/
theorem looksLike_L : Q.X.LooksLike Q.spells.L := by
  intro E _ p hp k
  -- Each lift of the fifth 2-cell is the patch of exactly one lift of the 3-cell.
  let patch (τ : LiftedCell p (Q.X.map (n := 3))) : LiftedCell p fun _ : Unit => Q.X.map (Q.spells.twoCell 4) :=
    ⟨(), τ.map.comp (Disc.lid.comp S.patch), by rw [← p.comp_assoc, τ.proj, Q.ball_comp_patch]⟩
  have hpatch : Function.Bijective patch := by
    refine ⟨fun τ τ' h => ?_, fun c => ?_⟩
    · have same : τ.cell = τ'.cell := Subsingleton.elim _ _
      exact LiftedCell.ext same (hp.lift_unique (by rw [τ.proj, τ'.proj, same]) _ (congrArg (·.map 0) h))
    · obtain ⟨τ, hτ, h₀⟩ := hp.exists_lift (Q.X.map (default : Q.X.Cell 3)) (Disc.lid (S.patch 0)) (c.map 0)
        (DFunLike.congr_fun (c.proj.trans (Q.ball_comp_patch default).symm) 0)
      exact ⟨⟨_, τ, hτ⟩, LiftedCell.ext rfl (hp.lift_unique ((patch _).proj.trans c.proj.symm) 0 h₀)⟩
  obtain ⟨cube, hcube, hlid⟩ := Disc.square_isFundamental.exists_succ
  have := homologyVanishes_of_cancel ((Q.spells.attachment_L.2.preimage hp).reindex (.ofBijective patch hpatch))
    ((Q.X.attachment 3).preimage hp) hcube (Q.boundary_ball hp hlid) k
  rwa [Q.dimLE.below_eq_univ] at this

theorem hasFundamentalGroup : HasFundamentalGroup Q.X G := Q.spells.hasFundamentalGroup Q.dimLE

theorem satisfiesD2 : SatisfiesD2 Q.X :=
  have := Q.dimLE.pathConnected
  Q.looksLike_L.satisfiesD2 Q.spells.attachment_L.1 Q.dimLE.nonempty_universalCover

theorem hasHomologyOfCircle : HasHomologyOfCircle Q.X :=
  Q.looksLike_L.hasHomologyOfCircle Q.spells Fin.castSucc rfl Q.spells.attachment_L.1 Q.hasFundamentalGroup
    abelianization_G

end Filling

/-- The complex L of the first four relators has the homology of a circle. -/
theorem PresentationComplex.hasHomologyOfCircle (P : PresentationComplex firstFour) : HasHomologyOfCircle P.K :=
  P.dimLE.looksLike.hasHomologyOfCircle P.spells id rfl P.spells.attachment_two (P.spells.hasFundamentalGroup P.dimLE)
    abelianization_firstFour

end RelationGap
