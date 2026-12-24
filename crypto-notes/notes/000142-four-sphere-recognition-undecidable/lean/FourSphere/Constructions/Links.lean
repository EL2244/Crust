import FourSphere.Surgery.FundamentalGroup

/-!
# Putting one link beside another

If two links lie far apart, then the group of their union is the free product of their groups.
-/
noncomputable section

namespace FourSphere

open Set Metric Monoid Monoid.Coprod

variable {ι κ E F G H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coords E] [NormedAddCommGroup F] [Group G] [Group H]

/-- What holds for all the loops near a sphere holds for its meridian. -/
theorem Holonomy.ReadsMeridian.transfer {X V : Set E} {Y : Set F} {m : Holonomy X G} {m' : Holonomy Y H} {φ : E → F}
    {S : ι → R 3 × R 2 → E} {i : ι} {g : G} {g' : H} (h : m.ReadsMeridian (S i) g) (framed : IsFramed V S)
    (reads : ∀ γ, (∀ t, γ t ∈ V) → m.Reads γ g → m'.Reads (φ ∘ γ) g') : m'.ReadsMeridian (φ ∘ S i) g' := by
  obtain ⟨r, framed⟩ := framed
  obtain ⟨s, pos, h⟩ := h
  exact ⟨min r s, lt_min framed.pos pos, fun x hx ε ε₀ lt => reads _ (fun t => (framed.emb i).mapsTo
    ⟨hx, (norm_smul_unit ε₀.le (norm_circle t)).trans_lt (lt_min_iff.1 lt).1⟩) (h x hx ε ε₀ (lt_min_iff.1 lt).2)⟩

theorem exists_nat_ball {C : Set F} (h : IsCompact C) : ∃ r : ℕ, (1 : ℝ) ≤ r ∧ C ⊆ ball 0 r := by
  obtain ⟨b, one, sub⟩ := h.isBounded.subset_ball_lt 1 0
  exact ⟨⌈b⌉₊, one.le.trans (Nat.le_ceil b), sub.trans (ball_subset_ball (Nat.le_ceil b))⟩

variable [Finite ι] [Finite κ] {S : ι → R 3 × R 2 → R 4} {S' : κ → R 3 × R 2 → R 4} {μ : ι → G} {ν : κ → H}

/-- A translation `χ` moves a ball around the link `S'` away from the link `S`. A loop in the complement of both links can be
shrunk across the second if it lies in the normal closure of the second group. -/
theorem HasGroup.exists_beside (h : HasGroup S μ) (h' : HasGroup S' ν) :
    ∃ (χ : R 4 → R 4) (r : ℕ) (m : Marking ((core S)ᶜ \ χ '' core S') (G ∗ H)), IsPLEmb χ univ univ ∧ (1 : ℝ) ≤ r ∧
      core S' ⊆ ball 0 r ∧ core S ⊆ (χ '' closedBall 0 r)ᶜ ∧ (∀ i, m.ReadsMeridian (S i) (inl (μ i))) ∧
      (∀ j, m.ReadsMeridian (χ ∘ S' j) (inr (ν j))) ∧ ∀ c, Coprod.fst c = 1 → m.DiesIn (fun _ h => h.1) c := by
  obtain ⟨framed, m, reads⟩ := h
  obtain ⟨framed', m', reads'⟩ := h'
  obtain ⟨s, -, inside⟩ := exists_nat_ball framed.isCompact_core
  obtain ⟨r, one, inside'⟩ := exists_nat_ball framed'.isCompact_core
  let v : R 4 := fun _ => (r + s : ℕ)
  have hχ : IsPLEmb (· + v) univ univ := ⟨.of_inverse (g := (· - v)) (by fun_prop) (by fun_prop)
    (mapsTo_univ _ _) (mapsTo_univ _ _) (by simp) (by simp) (.refl univ), by semilinear⟩
  have apart : core S ⊆ ((· + v) '' closedBall 0 r)ᶜ := by
    rintro _ hz ⟨z, near, rfl⟩
    have := norm_sub_le (z + v) z
    have := mem_ball_zero_iff.1 (inside hz); have := mem_closedBall_zero_iff.1 near
    have : (r + s : ℝ) ≤ ‖z + v - z‖ := by simpa [v] using (coord_bounds (y := z + v - z) le_rfl 0).2
    linarith
  obtain ⟨both, outer, inner, forget⟩ := m.exists_diff_local (one_pos.trans_le one)
    ((hχ.1.restrict (.of_isOpen isOpen_ball (subset_univ _))).codRestrict (subset_univ (core S)ᶜ)
      fun z hz mem => apart mem ⟨z, ball_subset_closedBall hz, rfl⟩) framed'.isCompact_core inside' m'
  have far := ((isCompact_closedBall (0 : R 4) r).image (continuousOn_univ.1 hχ.continuousOn)).isClosed.isOpen_compl
  exact ⟨_, r, both, hχ, one, inside', apart,
    fun i => (reads i).transfer (φ := id) (framed.restrict (.of_isOpen far (subset_univ _)) apart)
      fun γ mem h => outer γ _ h fun t bad => mem t (image_mono ball_subset_closedBall bad),
    fun j => (reads' j).transfer (framed'.restrict (.of_isOpen isOpen_ball (subset_univ _)) inside')
      fun γ mem h => inner γ _ h mem,
    fun c hc => m.diesIn _ _ fun γ h => hc ▸ forget γ c h⟩

/-- The split union of two links. -/
theorem HasGroup.exists_union (h : HasGroup S μ) (h' : HasGroup S' ν) :
    ∃ L, HasGroup L (Sum.elim (inl ∘ μ) (inr ∘ ν) : ι ⊕ κ → G ∗ H) := by
  obtain ⟨χ, r, m, hχ, -, inside, apart, reads, reads', -⟩ := h.exists_beside h'
  have compact := (isCompact_closedBall (0 : R 4) r).image_of_continuousOn (hχ.continuousOn.mono (subset_univ _))
  have far := IsOpenIn.of_isOpen compact.isClosed.isOpen_compl (subset_univ _)
  have near := IsOpenIn.of_isOpen (isOpen_ball (x := (0 : R 4)) (ε := r)) (subset_univ _)
  obtain ⟨a, first⟩ := h.1.restrict far apart
  obtain ⟨b, second⟩ := h'.1.restrict near inside
  have pos := lt_min first.pos second.pos
  replace first := first.mono pos (min_le_left a b)
  replace second := second.mono pos (min_le_right a b)
  have ne {i j x y} (hx : x ∈ tube (min a b)) (hy : y ∈ tube (min a b)) : χ (S' j y) ≠ S i x :=
    fun e => (first.emb i).mapsTo hx ⟨_, ball_subset_closedBall ((second.emb j).mapsTo hy), e⟩
  replace second := second.map (hχ.restrict near)
  refine ⟨Sum.elim S fun j => χ ∘ S' j, ⟨_, pos, Sum.rec (fun i => (first.emb i).enlarge far) second.emb, ?_⟩, ?_⟩
  · rintro (i | i) (j | j) x hx y hy e
    exacts [congrArg _ (first.disjoint i j x hx y hy e), (ne hx hy e.symm).elim, (ne hy hx e).elim,
      congrArg _ (second.disjoint i j x hx y hy e)]
  · rw [show (core (Sum.elim S fun j => χ ∘ S' j))ᶜ = (core S)ᶜ \ χ '' core S' by rw [← core_comp]; ext; simp [core]]
    exact ⟨m, Sum.rec reads reads'⟩

end FourSphere
