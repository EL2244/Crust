import RelationGap.Background.FundamentalGroup.VanKampen

/-!
# The universal cover of a CW complex

Van Kampen's theorem provides a flat connection, with values in the fundamental group, for which the holonomy of every loop
is its own class. The covering space of this connection is simply connected.
-/

open Set
open PathConnectedSpace (somePath)

namespace RelationGap

variable {X Γ : Type} [TopologicalSpace X] [Group Γ]

namespace Total

/-- A path in the cover changes the sheet by the holonomy of its projection. -/
theorem sheet_target {τ : X → X → Γ} {hτ : IsFlat univ τ} {e e' : Total hτ} (γ : Path e e') :
    e'.sheet = e.sheet * holonomy τ (γ.map (proj hτ).continuous).toEdge := by
  have h := IsParallel.holonomy_eq (f := proj hτ) (continuous_iff.1 continuous_id).2 γ.toEdge fun _ => trivial
  simp only [Path.toEdge, edge_vertex_zero, edge_vertex_one, Path.coe_toContinuousMap, Path.source, Path.target] at h
  exact h

theorem simplyConnected [PathConnectedSpace X] {x : X} {τ : X → X → FundamentalGroup X x} (hτ : IsFlat univ τ)
    (h : ∀ γ : Path x x, holonomy τ γ.toEdge = loopClass γ) : SimplyConnectedSpace (Total hτ) := by
  -- Between any two points, the holonomy matches the homotopy classes of paths with the elements of the group.
  have injective {y z : X} {γ δ : Path y z} (same : holonomy τ γ.toEdge = holonomy τ δ.toEdge) : γ.Homotopic δ :=
    (closeUp_eq_iff (x := x)).1 (by simp only [closeUp, ← h, hτ.isCocycle.trans, same])
  have surjective (y z : X) (g) : ∃ γ : Path y z, holonomy τ γ.toEdge = g := by
    obtain ⟨γ, hγ⟩ := loopClass_surjective ((holonomy τ (somePath y x).toEdge)⁻¹ * g * (holonomy τ (somePath x z).toEdge)⁻¹)
    refine ⟨(somePath y x).trans (γ.trans (somePath x z)), ?_⟩
    rw [hτ.isCocycle.trans, hτ.isCocycle.trans, h γ, hγ, inv_mul_cancel_right, mul_inv_cancel_left]
  refine simply_connected_iff_paths_homotopic'.2 ⟨⟨⟨x, 1⟩, fun e e' => ?_⟩, fun γ δ =>
    ((isCoveringMap hτ).homotopicRel_iff_comp ⟨0, by simp⟩).2
      (injective (mul_left_cancel ((sheet_target γ).symm.trans (sheet_target δ))))⟩
  obtain ⟨γ, hγ⟩ := surjective e.base e'.base (e.sheet⁻¹ * e'.sheet)
  obtain ⟨g, hg, h₀⟩ := (isCoveringMap hτ).exists_lift γ.toContinuousMap 0 e γ.source.symm
  refine ⟨g, h₀, Total.ext ((DFunLike.congr_fun hg 1).trans γ.target) ((sheet_target ⟨g, h₀, rfl⟩).trans ?_)⟩
  show _ * holonomy τ (edge ((proj hτ).comp g) 0 1) = _
  rw [hg, ← Path.toEdge, hγ, mul_inv_cancel_left]

end Total

/-- Every connected CW complex of finite dimension has a universal cover. -/
theorem CWSpace.DimLE.nonempty_universalCover {Y : CWSpace} [PathConnectedSpace Y] {d : ℕ} (hY : Y.DimLE d) :
    Nonempty (UniversalCover Y) := by
  obtain ⟨r, ⟨P⟩⟩ := Y.exists_spells
  obtain ⟨τ, hτ, h⟩ := P.exists_connection hY
  obtain ⟨ρ, hρ⟩ := P.exists_leftInverse hY hτ.isCocycle h (Classical.arbitrary Y)
  have := Total.simplyConnected (hτ.map ρ) fun γ => (hτ.holonomy_map ρ _).trans (hρ γ)
  exact ⟨Total (hτ.map ρ), _, Total.isCoveringMap _⟩

end RelationGap
