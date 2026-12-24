import FourSphere.Homotopy.Spheres

/-!
# A knot inside a ball

If a compact set `C` of `ℝ⁴` is placed in a ball of a 4-manifold, then the group of its complement is the free product
of the group of the manifold and the group of `ℝ⁴ \ C`, because a shell around `C` is simply connected.
-/
noncomputable section

namespace FourSphere

open Set Metric Holonomy Monoid Monoid.Coprod

variable {E G H : Type} [TopologicalSpace E] [Group G] [Group H] {X : Set E} {C : Set (R 4)} {χ : R 4 → E} {r ρ : ℝ}

private theorem exists_smaller_radius (compact : IsCompact C) (pos : 0 < r) (sub : C ⊆ ball 0 r) :
    ∃ ρ, 0 ≤ ρ ∧ ρ < r ∧ C ⊆ closedBall 0 ρ :=
  let ⟨ρ, hρ, inner⟩ := exists_pos_lt_subset_ball pos compact.isClosed sub
  ⟨ρ, hρ.1.le, hρ.2, inner.trans ball_subset_closedBall⟩

private theorem isSimplyConnected_shell (nonneg : 0 ≤ ρ) (lt : ρ < r) :
    IsSimplyConnected {y : R 4 | ρ < ‖y‖ ∧ ‖y‖ < r} :=
  let ⟨_, above, below⟩ := exists_between lt
  (isShell_between nonneg above below).isSimplyConnected

/-- Nothing is lost by looking only at a ball around `C`. -/
theorem isPiOneIso_ball_diff (connected : IsPathConnected Cᶜ) (compact : IsCompact C) (pos : 0 < r)
    (sub : C ⊆ ball 0 r) :
    IsPiOneIso id (ball 0 r \ C) Cᶜ := by
  obtain ⟨ρ, nonneg, lt, inner⟩ := exists_smaller_radius compact pos sub
  have far {y} (h : ρ < ‖y‖) : y ∉ C := fun hy => not_le.2 h (mem_closedBall_zero_iff.1 (inner hy))
  have s : IsSplitting Cᶜ (ball 0 r \ C) {y | ρ < ‖y‖} {y | ρ < ‖y‖ ∧ ‖y‖ < r} :=
    ⟨.of_isOpen (isOpen_ball.sdiff compact.isClosed) fun _ h => h.2,
      .of_isOpen (isOpen_lt continuous_const continuous_norm) fun _ => far,
      fun y hy => (lt_or_ge ‖y‖ r).imp (fun h => ⟨mem_ball_zero_iff.2 h, hy⟩) lt.trans_le,
      fun y => ⟨fun h => ⟨⟨mem_ball_zero_iff.2 h.2, far h.1⟩, h.1⟩, fun h => ⟨h.2, mem_ball_zero_iff.1 h.1.1⟩⟩,
      (isSimplyConnected_shell nonneg lt).isPathConnected⟩
  exact s.isPiOneIso (.of_isSimplyConnected (.inclusion s.subset_right) (isSimplyConnected_shell nonneg lt)
    (isShell_outside nonneg lt).isSimplyConnected) (.inr connected)

theorem Marking.exists_ball_diff (k : Marking Cᶜ G) (compact : IsCompact C) {r : ℝ} (pos : 0 < r) (sub : C ⊆ ball 0 r) :
    ∃ m : Marking (ball 0 r \ C) G, ∀ γ g, m.Reads γ g ↔ k.Reads γ g ∧ ∀ t, γ t ∈ ball 0 r :=
  ⟨((isPiOneIso_ball_diff k.isPathConnected compact pos sub).isMarking_comap.2 k.isMarking).toMarking, fun _ _ =>
    (reads_restrict (m := k.toHolonomy) (A := ball 0 r \ C) fun _ h => h.2).trans
      (and_congr_right fun h => forall_congr' fun t => and_iff_left (h.mem t))⟩

variable [T2Space E]

/-- A shell in a chart cuts the space into an outside and an inside. -/
private theorem isSplitting_chart (hχ : IsOpenEmb χ (ball 0 r) X) (nonneg : 0 ≤ ρ) (lt : ρ < r)
    (sub : C ⊆ closedBall 0 ρ) :
    IsSplitting (X \ χ '' C) (X \ χ '' closedBall 0 ρ) (χ '' (ball 0 r \ C)) (χ '' {y | ρ < ‖y‖ ∧ ‖y‖ < r}) := by
  have inner : closedBall (0 : R 4) ρ ⊆ ball 0 r := closedBall_subset_ball lt
  refine ⟨⟨_, ((isCompact_closedBall 0 ρ).image_of_continuousOn (hχ.continuousOn.mono inner)).isClosed.isOpen_compl,
      Set.ext fun x => ⟨fun h => ⟨h.2, h.1, fun hx => h.2 (image_mono sub hx)⟩, fun h => ⟨h.2.1, h.1⟩⟩⟩,
    (hχ.diff (sub.trans inner)).isOpenIn_image, fun x hx => or_iff_not_imp_right.2 fun no => ⟨hx.1, ?_⟩, fun x =>
    ⟨?_, ?_⟩, (hχ.isPiOneIso (fun _ h => mem_ball_zero_iff.2 h.2)
      (isSimplyConnected_shell nonneg lt).isPathConnected).isPathConnected_target⟩
  · rintro ⟨y, hy, rfl⟩
    exact no ⟨y, ⟨inner hy, fun h => hx.2 ⟨y, h, rfl⟩⟩, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    have mem : y ∈ ball 0 r \ closedBall 0 ρ := by simpa using hy.symm
    exact ⟨(hχ.diff inner).mapsTo mem, y, ⟨mem.1, fun h => mem.2 (sub h)⟩, rfl⟩
  · rintro ⟨hx, y, hy, rfl⟩
    exact ⟨y, ⟨not_le.1 fun h => hx.2 ⟨y, mem_closedBall_zero_iff.2 h, rfl⟩, mem_ball_zero_iff.1 hy.1⟩, rfl⟩

/-- **The group of a knot in a ball** is a free product. Loops outside the ball read in the first factor, loops inside
it read in the second, and restoring the knot kills the second factor. -/
theorem Marking.exists_diff_local (m : Marking X G) {χ : R 4 → E} {r : ℝ} (pos : 0 < r) (hχ : IsOpenEmb χ (ball 0 r) X)
    {C : Set (R 4)} (compact : IsCompact C) (sub : C ⊆ ball 0 r) (k : Marking Cᶜ H) :
    ∃ m' : Marking (X \ χ '' C) (G ∗ H),
      (∀ γ g, m.Reads γ g → (∀ t, γ t ∉ χ '' ball 0 r) → m'.Reads γ (inl g)) ∧
      (∀ γ h, k.Reads γ h → (∀ t, γ t ∈ ball 0 r) → m'.Reads (χ ∘ γ) (inr h)) ∧
      ∀ γ c, m'.Reads γ c → m.Reads γ (Coprod.fst c) := by
  obtain ⟨ρ, nonneg, lt, inner⟩ := exists_smaller_radius compact pos sub
  have s := isSplitting_chart hχ nonneg lt inner
  have s₀ := isSplitting_chart hχ nonneg lt (empty_subset _)
  rw [image_empty, sdiff_empty, sdiff_empty] at s₀
  have image {A} (sub : A ⊆ ball 0 r) (h : IsSimplyConnected A) : IsSimplyConnected (χ '' A) :=
    (hχ.isPiOneIso sub h.isPathConnected).isSimplyConnected_iff.1 h
  have shell := image (fun _ h => mem_ball_zero_iff.2 h.2) (isSimplyConnected_shell nonneg lt)
  have chart := image Subset.rfl ((convex_ball 0 r).isSimplyConnected ⟨0, mem_ball_self pos⟩)
  -- the outside has the group of `X`, and the inside has the group of the knot
  have outside : (m.restrict s₀.left.subset).IsMarking :=
    (s₀.isPiOneIso (.of_isSimplyConnected (.inclusion s₀.subset_right) shell chart)
      (.inr m.isPathConnected)).isMarking_comap.2 m.isMarking
  obtain ⟨k', hk'⟩ := k.exists_ball_diff compact pos sub
  obtain ⟨b, inside, induces⟩ := (hχ.isPiOneIso (fun _ h => h.1) k'.isPathConnected).exists_push k'.isMarking
  obtain ⟨w, hw⟩ := s.connected.nonempty
  obtain ⟨m', hm', left, right⟩ := s.exists_coprod shell hw outside inside
  refine ⟨hm'.toMarking, fun γ g h far => ?_, fun γ g h near => ?_, fun γ c => ?_⟩
  · exact (Induces.of_loops outside.isPathConnected _ (.inclusion s.left.subset) left).reads
      ((reads_restrict _).2 ⟨h, fun t => ⟨h.mem t, fun mem => far t (image_mono (closedBall_subset_ball lt) mem)⟩⟩)
  · exact (Induces.of_loops inside.isPathConnected _ (.inclusion s.right.subset) right).reads
      (induces.reads ((hk' γ g).2 ⟨h, near⟩))
  · have fill : X \ χ '' C ⊆ X := fun _ h => h.1
    refine (Induces.of_loops (m' := m.toHolonomy) hm'.isPathConnected _ (.inclusion fill)
      (s.hol_eq (m := m'.map Coprod.fst) (k := m.restrict fill) outside.isPathConnected inside.isPathConnected hw
        (fun p => ?_) fun p => ?_)).reads
    · rw [map_hol, left, fst_apply_inl]; rfl
    · rw [map_hol, right, fst_apply_inr]
      exact chart.hol_eq_one (m.restrict s₀.right.subset) (p.mono (image_mono fun _ h => h.1))

/-- A knot in a ball of a simply connected space has the same group as in `ℝ⁴`. -/
theorem _root_.IsSimplyConnected.nonempty_marking_diff_local (h : IsSimplyConnected X) (pos : 0 < r)
    (hχ : IsOpenEmb χ (ball 0 r) X) (compact : IsCompact C) (sub : C ⊆ ball 0 r) (k : Marking Cᶜ H) :
    Nonempty (Marking (X \ χ '' C) H) := by
  obtain ⟨m⟩ := h.nonempty_marking (G := Unit)
  obtain ⟨m', -⟩ := m.exists_diff_local pos hχ compact sub k
  exact ⟨m'.ofEquiv (.punitCoprod _)⟩

end FourSphere
