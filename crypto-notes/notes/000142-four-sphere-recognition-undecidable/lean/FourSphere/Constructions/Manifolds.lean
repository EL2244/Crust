import FourSphere.Constructions.Links
import FourSphere.Surgery.Cancellation
import FourSphere.Surgery.Algorithm
import FourSphere.Sliding
import FourSphere.Groups.AfterSurgery

/-!
# The manifolds `Σ_w` (Section 7.2)

Put two copies of the knot `K` into a chart of a 4-manifold `N`, and send the meridian of each on a detour along the test
element of the other. Surgery on the two knots and the two circles gives the connected sum of `N` and `Σ_w`.
-/
noncomputable section

namespace FourSphere

open Set Metric Monoid Monoid.Coprod Complexity

variable {α ι E A G : Type} [Coded α] [Finite ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [Coords E] [Group A] [Group G]
  {N : Set E} {χ : R 4 → E}

/-- A chart can be rescaled to any radius. -/
theorem IsPLEmb.exists_rescaled (h : IsPLEmb χ (ball 0 1) N) {r : ℕ} (pos : (0 : ℝ) < r) :
    ∃ χ' : R 4 → E, IsPLEmb χ' (ball 0 r) N := by
  obtain ⟨ε, hε⟩ : ∃ ε : ℚ, (r : ℝ)⁻¹ = ε := ⟨(r : ℚ)⁻¹, by push_cast; rfl⟩
  have mem (y : R 4) : (r : ℝ) • y ∈ ball 0 r ↔ y ∈ ball 0 1 := by simp [norm_smul, mul_lt_iff_lt_one_right pos]
  exact ⟨_, h.comp (f := fun y : R 4 => (r : ℝ)⁻¹ • y) ⟨.of_inverse (g := fun y => (r : ℝ) • y)
    (by fun_prop) (by fun_prop) (fun y hy => (mem _).1 (by rwa [smul_inv_smul₀ pos.ne'])) (fun y => (mem y).2)
    (fun y _ => smul_inv_smul₀ pos.ne' y) (fun y _ => inv_smul_smul₀ pos.ne' y) (.refl _), by rw [hε]; semilinear⟩⟩

/-- A move in a chart extends to the whole space. -/
theorem IsMove.exists_extension {B : Set (R 4)} {k : Equiv.Perm (R 4)} (hk : IsMove B k) (hχ : IsPLEmb χ B N)
    (hB : IsSemilinear B) (hN : IsSemilinear N) : ∃ g, IsPLEquiv g N N ∧ EqOn (g ∘ χ) (χ ∘ k) B := by
  obtain ⟨C, hC, sub, fix⟩ := hk.support
  obtain ⟨g, hg, eq, -⟩ := DisjointEmbs.exists_extension (f := fun _ : Unit => χ) ⟨fun _ => hχ, by simp⟩ hN
    (hk.isPLEquiv hB) sub hC fun z hz => fix z hz.2
  exact ⟨g, hg, eq ()⟩

/-- Put a link into a chart of `N`, and do surgery on it and on its meridians, sent on the detours `c i a`. If the detours are
trivial, the result is `N` again. In any case, the fundamental group gains the group of the link, with the relators
`μ i * c i a`, as a free factor. -/
theorem HasGroup.exists_surgeries {S : ι → R 3 × R 2 → R 4} {μ : ι → G} (h : HasGroup S μ) {c : ι → α → G}
    (hc : ∀ i, IsComputableWord (c i)) (hN : IsSemilinear N) (chart : IsPLEmb χ (ball 0 1) N) (mN : Marking N A) :
    ∃ M : α → Set (Roomier (Roomier E 3 2) 2 3), Effective M ∧ ∀ a,
      (∃ S T φ, DoubleSurgery (ι := ι) N S T (M a) ∅ φ) ∧ ((∀ i, c i a = 1) → ∃ g, IsPLEquiv g N (M a)) ∧
      ∀ (H : Type) [Group H] (f : G →* H), IsQuotientBy f (range fun i => μ i * c i a) →
        Nonempty (Marking (M a) (A ∗ H)) := by
  obtain ⟨framed, m, reads⟩ := h
  have compact := framed.isCompact_core
  obtain ⟨r, one, inside⟩ := exists_nat_ball compact
  have pos := one_pos.trans_le one
  obtain ⟨χ, hχ⟩ := chart.exists_rescaled pos
  have hS := framed.restrict (.of_isOpen isOpen_ball (subset_univ _)) inside
  have hB : IsSemilinear (ball (0 : R 4) r) := by semilinear
  have openΩ := (isOpen_ball (x := (0 : R 4)) (ε := r)).sdiff compact.isClosed
  obtain ⟨mΩ, readsΩ⟩ := m.exists_ball_diff compact pos inside
  -- the meridians `T` cancel the link, and `T' a` are the meridians with their detours
  obtain ⟨T, hT, meridian, _, cancels⟩ := hS.exists_cancelling_meridians (m := mΩ.toHolonomy) hB hχ hN Subset.rfl
    fun i => (reads i).transfer (φ := id) hS fun γ mem h => (readsΩ γ _).2 ⟨h, mem⟩
  obtain ⟨T', effective, detours⟩ := exists_detours openΩ (by semilinear) mΩ hT meridian hc
  choose hT' cores slide using detours
  obtain ⟨M, φ, hM, -, done⟩ := exists_effective_doubleSurgery (T := fun a i => χ ∘ T' a i) (C := ∅) hN (by semilinear)
    (hS.map hχ).isSemilinear (fun i => by semilinear) fun a => (hS.map hχ).exists_doubleSurgery
      (by rw [core_comp]; exact (hT' a).map ⟨hχ.diff inside, hχ.isSemilinear⟩) hN isCompact_empty (empty_subset _)
  refine ⟨M, hM, fun a => ⟨⟨_, _, _, done a⟩, fun trivial_detours => ?_, fun H _ f quot => ?_⟩⟩
  · -- slide the detours away, and cancel
    obtain ⟨k, hk, same⟩ := slide a _ openΩ Subset.rfl fun i => trivial_detours i ▸ mΩ.diesIn_one _
    obtain ⟨g, hg, eq⟩ := (hk.mono fun _ h => h.1).exists_extension hχ hB hN
    have hT := hT.enlarge (.diff compact.isClosed)
    exact (cancels.unique (done a) hg
      ((hS.sameGerm (.refl _) hS.core_subset eq).trans ((hk.sameGerm hS fun _ h => h.2).map χ))
      ((hT.sameGerm (.refl _) hT.core_subset eq).trans (same.map χ))).imp fun _ => And.left
  · obtain ⟨both, -, inner, -⟩ := mN.exists_diff_local pos hχ.1 compact inside m
    obtain ⟨m', -⟩ := (done a).exists_marking Subset.rfl (by simp [core_comp]) both
      (fun i => inner _ _ ((readsΩ _ _).1 (cores a i)).1 ((readsΩ _ _).1 (cores a i)).2)
      (by simpa only [← range_comp, Function.comp_def] using quot.coprod A)
    exact ⟨by simpa using m'⟩

/-- **The manifolds `N # Σ_w`**, as semilinear sets. -/
theorem IsKnotGroup.exists_manifolds {μ : G} (h : IsKnotGroup G μ) {u : α → G} (hu : IsComputableWord u)
    (hN : IsSemilinear N) (chart : IsPLEmb χ (ball 0 1) N) (mN : Marking N A) :
    ∃ M : α → Set (Roomier (Roomier E 3 2) 2 3), Effective M ∧ ∀ a,
      (∃ S T φ, DoubleSurgery (ι := Unit ⊕ Unit) N S T (M a) ∅ φ) ∧ (u a = 1 → ∃ g, IsPLEquiv g N (M a)) ∧
      Nonempty (Marking (M a) (A ∗ ((G ∗ G) ⧸ Subgroup.normalClosure (crossRelators μ (u a))))) := by
  obtain ⟨S, h⟩ := h
  obtain ⟨L, twoCopies⟩ := h.exists_union h
  obtain ⟨M, hM, spec⟩ := twoCopies.exists_surgeries
    (c := Sum.elim (fun _ a => (inr (u a))⁻¹) fun _ a => (inl (u a))⁻¹)
    (by rintro (_ | _); exacts [(hu.map (inr (M := G))).inv, (hu.map (inl (N := G))).inv]) hN chart mN
  refine ⟨M, hM, fun a => ⟨(spec a).1, fun one => (spec a).2.1 (by simp [one]), (spec a).2.2 _ (QuotientGroup.mk' _) ?_⟩⟩
  convert IsQuotientBy.mk' (crossRelators μ (u a)) using 1
  ext; simp [crossRelators, eq_comm]

end FourSphere
