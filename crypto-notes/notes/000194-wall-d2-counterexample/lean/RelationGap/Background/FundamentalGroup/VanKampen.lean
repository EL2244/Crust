import RelationGap.Background.FundamentalGroup.Basic
import RelationGap.Background.FundamentalGroup.Existence

/-!
# The fundamental group of a CW complex

The 1-cells and 2-cells of a connected CW complex of finite dimension give a presentation. If the complex has one vertex,
the presented group is its fundamental group. In general the presented group is that of the complex with its vertices
identified, and the fundamental group is a retract of it. This spares us the choice of a maximal tree.
-/

open Set

namespace RelationGap

open Disc

namespace CWSpace

variable {Y : CWSpace} {S J : Type} {r : J → FreeGroup S} {d : ℕ}

variable (Y) in
/-- Every 2-cell spells a word: its holonomy, when each 1-cell is given its own letter. -/
theorem exists_spells : ∃ r : Y.Cell 2 → FreeGroup (Y.Cell 1), Nonempty (Y.Spells r) := by
  obtain ⟨τ, hτ, h⟩ := Y.exists_flat_graph FreeGroup.of
  refine ⟨fun j => around (holonomy τ) (Y.map j), ⟨.refl _, .refl _, fun {Γ _ c} hc j => ?_⟩⟩
  obtain ⟨g, hg⟩ := Y.exists_gauge (n := 0) hc (hτ.isCocycle.map (FreeGroup.lift fun e => c (along (Y.map e))))
    (by simp [h])
  have hside (i : Fin 4) := hg (side (Y.map j) i) fun x => (Y.attachment 2).cell_mem_iff.2 (side_mem_sphere i x)
  refine isConj_iff.2 ⟨g (Y.map j (corner 0)), ?_⟩
  simp only [around, map_mul, Equiv.refl_apply, hside]
  simp [gauge, side, mul_assoc]

theorem DimLE.below_add_two (hY : Y.DimLE d) : Y.below (d + 2) = univ :=
  DimLE.below_eq_univ fun m hm => hY m (by omega)

private theorem joined_vertex [Unique (Y.Cell 0)] (n : ℕ) : ∀ y ∈ Y.below n, Joined (Y.map (default : Y.Cell 0) 0) y := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro y hy
    obtain hy | ⟨e, x, rfl⟩ := (Y.attachment n).mem_iff.1 hy
    · exact ih y hy
    cases n with
    | zero => exact Unique.eq_default e ▸ ⟨(PathConnectedSpace.somePath 0 x).map (Y.map e).continuous⟩
    | succ n =>
      exact (ih (Y.map e (lid 0)) ((Y.attachment _).cell_mem_iff.2 (sphere_succ.ge (.inr ⟨0, rfl⟩)))).trans
        ⟨(PathConnectedSpace.somePath _ x).map (Y.map e).continuous⟩

/-- A complex with one vertex is path-connected. -/
theorem DimLE.pathConnected [Unique (Y.Cell 0)] (hY : Y.DimLE d) : PathConnectedSpace Y :=
  have joined (y : Y) := joined_vertex _ y (hY.below_eq_univ.ge trivial)
  ⟨⟨Y.map (default : Y.Cell 0) 0⟩, fun x y => (joined x).symm.trans (joined y)⟩

namespace Spells

/-- There is a flat connection whose holonomy takes each 1-cell to its generator in the presented group. -/
theorem exists_connection (P : Y.Spells r) (hY : Y.DimLE d) : ∃ τ : Y → Y → PresentedGroup (range r),
    IsFlat univ τ ∧ ∀ s, holonomy τ (along (Y.map (P.oneCell s))) = .of s :=
  hY.below_add_two ▸ P.exists_flat PresentedGroup.of
    (fun j => (PresentedGroup.mk_eq_lift _).symm.trans (PresentedGroup.one_of_mem (mem_range_self j))) d

/-- The class of a loop can be recovered from that holonomy. -/
theorem exists_leftInverse [PathConnectedSpace Y] (P : Y.Spells r) (hY : Y.DimLE d)
    {c : C(Δ 1, Y) → PresentedGroup (range r)} (hc : IsCocycle univ c) (h : ∀ s, c (along (Y.map (P.oneCell s))) = .of s)
    (y : Y) : ∃ ρ : PresentedGroup (range r) →* FundamentalGroup Y y, ∀ γ, ρ (c γ.toEdge) = loopClass γ := by
  obtain ⟨t, ht, hmk⟩ := exists_tautological y
  let ρ := PresentedGroup.toGroup (rels := range r) (f := fun s => t (along (Y.map (P.oneCell s)))) <| by
    rintro _ ⟨j, rfl⟩
    have join := ht.edge_mul_edge (Y.map (P.twoCell j)) fun _ => trivial
    have : around t (Y.map (P.twoCell j)) = 1 := by
      simpa [around, side, join] using mul_eq_left.1 (join (corner 0) _ _)
    exact isConj_one_right.1 (this ▸ P.spells (ht.mono (subset_univ _)) j)
  obtain ⟨g, hg⟩ := Y.exists_gauge (n := d) ((hc.map ρ).mono (subset_univ _)) (ht.mono (subset_univ _))
    (P.oneCell.surjective.forall.2 fun s => by simp only [h, ρ, PresentedGroup.toGroup.of])
  refine ⟨.mk' (fun x => g y * ρ x * (g y)⁻¹) fun _ _ => by rw [map_mul, conj_mul], fun γ => ?_⟩
  rw [← hmk, hg _ (by simp [hY.below_add_two])]
  simp [gauge, Path.toEdge]

/-- The fundamental group is a retract of the presented group. -/
theorem exists_retract [PathConnectedSpace Y] (P : Y.Spells r) (hY : Y.DimLE d) (y : Y) :
    ∃ (ι : FundamentalGroup Y y →* PresentedGroup (range r))
      (ρ : PresentedGroup (range r) →* FundamentalGroup Y y), ∀ g, ρ (ι g) = g := by
  obtain ⟨τ, hτ, h⟩ := P.exists_connection hY
  obtain ⟨ι, hι⟩ := hτ.isCocycle.exists_hom y
  obtain ⟨ρ, hρ⟩ := P.exists_leftInverse hY hτ.isCocycle h y
  exact ⟨ι, ρ, loopClass_surjective.forall.2 fun γ => by rw [hι, hρ]⟩

/-- **Van Kampen's theorem** for a complex with one vertex. Every 1-cell is a loop, so the holonomy takes every value. -/
theorem hasFundamentalGroup [Unique (Y.Cell 0)] (P : Y.Spells r) (hY : Y.DimLE d) :
    HasFundamentalGroup Y (PresentedGroup (range r)) := by
  have connected := hY.pathConnected
  let v := Y.map (default : Y.Cell 0) 0
  obtain ⟨τ, hτ, h⟩ := P.exists_connection hY
  obtain ⟨ι, hι⟩ := hτ.isCocycle.exists_hom v
  obtain ⟨ρ, hρ⟩ := P.exists_leftInverse hY hτ.isCocycle h v
  have inverse : Function.LeftInverse ρ ι := loopClass_surjective.forall.2 fun γ => by rw [hι, hρ]
  refine ⟨connected, v, ⟨.ofBijective ι ⟨inverse.injective, PresentedGroup.generated_by _ ι.range fun s => ?_⟩⟩⟩
  have ends (e : Y.Cell 1) (x : Disc 1) (hx : x ∈ sphere 1) : Y.map e x = v := by
    obtain ⟨w, z, hw⟩ := ((Y.attachment 0).mem_iff.1 ((Y.attachment 1).cell_mem_iff (j := e).2 hx)).resolve_left (by simp)
    rw [← hw, Unique.eq_default w, Subsingleton.elim z 0]
  exact ⟨loopClass (.ofEdge (along (Y.map (P.oneCell s))) (by simp [along, ends, sphere_one])
    (by simp [along, ends, sphere_one])), by rw [hι, Path.toEdge_ofEdge, h]⟩

end Spells

end CWSpace

end RelationGap
