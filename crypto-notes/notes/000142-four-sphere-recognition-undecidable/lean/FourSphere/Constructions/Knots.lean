import FourSphere.Constructions.Links
import FourSphere.Surgery.Cancellation
import FourSphere.Surgery.Algorithm
import FourSphere.Sliding
import FourSphere.TwistSpin
import FourSphere.Groups.AfterSurgery

/-!
# The knot `K`, and the knots `K_w` (Section 7.2)

Put a knot `S'` beside a knot `S`, and send the meridian of `S` on a detour `c` that can be shrunk if `S'` is ignored. Then
surgery on `S` and on this circle still cancel, so `S'` becomes a new knot in `ℝ⁴`. But in the complement of `S'` the detour is
essential, so the group of the new knot has the relator `μ c`.

Repeating this once for each block gives the knot `K` of Proposition 7.2. Doing it once more, with the unknot as `S'`, gives
the knots `K_w`.
-/
noncomputable section

namespace FourSphere

open Set Metric Monoid Monoid.Coprod Complexity

variable {α G H : Type} [Coded α] [Group G] [Group H] {S S' : Unit → R 3 × R 2 → R 4} {μ : G} {ν : H}

/-- **One knot swallows another.** The new knot is the image of `S'` under `ψ a`. If the detour is trivial, then it is the
image under an embedding of the whole unit ball. -/
theorem HasGroup.exists_swallow (h : HasGroup S fun _ => μ) (h' : HasGroup S' fun _ => ν) {c : α → G ∗ H}
    (hc : IsComputableWord c) (shrinks : ∀ a, Coprod.fst (c a) = 1) :
    ∃ ψ : α → R 4 → R 4, EffectiveMap ψ ∧ ∀ a,
      (∀ (K : Type) [Group K] (f : G ∗ H →* K), IsQuotientBy f {inl μ * c a} →
        HasGroup (fun j => ψ a ∘ S' j) fun _ => f (inr ν)) ∧
      (c a = 1 → ∃ e, IsPLEmb e (ball 0 1) univ ∧ EqOn e (ψ a) (core S')) := by
  -- the second knot `C` lies in a ball `B` beside the first
  obtain ⟨χ, r, m, hχ, one, inside, apart, reads, reads', dies⟩ := h.exists_beside h'
  have hS := h.1
  have cχ : Continuous χ := continuousOn_univ.1 hχ.continuousOn
  have all : IsSemilinear (univ : Set (R 4)) := by semilinear
  have compactB := (isCompact_closedBall (0 : R 4) r).image cχ
  have compactC := h'.1.isCompact_core.image cχ
  have CB : χ '' core S' ⊆ χ '' closedBall 0 r := image_mono (inside.trans ball_subset_closedBall)
  have closedS := hS.isCompact_core.isClosed
  have far := compactB.isClosed.isOpen_compl
  have openΩ := closedS.isOpen_compl.sdiff compactC.isClosed
  have sub : (χ '' closedBall 0 r)ᶜ \ core S ⊆ (core S)ᶜ \ χ '' core S' := fun z hz => ⟨hz.2, mt (@CB z) hz.1⟩
  -- its meridian `T` cancels the first knot, and `T' a` is the meridian with a detour
  obtain ⟨T, hT, meridian, _, cancels⟩ := (hS.restrict (.of_isOpen far (subset_univ _)) apart).exists_cancelling_meridians
    (by semilinear) (.inclusion (.of_isOpen far (subset_univ _))) all sub reads
  obtain ⟨T', effective, detours⟩ := exists_detours openΩ (by semilinear) m
    (hT.enlarge (.of_isOpen (far.sdiff closedS) sub)) meridian fun _ => hc
  choose hT' cores slide using detours
  have framed (a) : IsFramed (univ \ core S) (T' a) := (hT' a).enlarge (.of_isOpen openΩ fun z hz => ⟨trivial, hz.1⟩)
  -- the detour can be slid away across the second knot, so `T' a` cancels the first knot too
  obtain ⟨φ, hφ, done⟩ := exists_effective_doubleSurgery_to (C := χ '' core S') all all (by semilinear) hS.isSemilinear
    effective fun a => by
      obtain ⟨k, hk, same⟩ := slide a _ closedS.isOpen_compl _ fun _ => dies _ (shrinks a)
      exact (cancels.transfer ((hk.mono (subset_univ _)).isPLEquiv all) (hk.sameGerm hS Subset.rfl) same hS (framed a)
        compactC fun z hz => ⟨⟨trivial, fun bad => apart bad (CB hz)⟩, fun bad => ((hT' a).core_subset bad).2 hz⟩).imp
        fun _ => And.left
  refine ⟨fun a => φ a ∘ χ, by semilinear, fun a => ⟨fun K _ f quot => ?_, fun trivial_detour => ?_⟩⟩
  · obtain ⟨V, near, isOpen, done, emb⟩ := (done a).exists_nhds
    have hS' := (h'.1.map hχ).restrict isOpen (core_comp χ S' ▸ near)
    obtain ⟨m', transfer⟩ := done.exists_marking near (by ext; simp [and_comm]) m (cores a) (f := f) (by rwa [range_const])
    rw [HasGroup, show (core fun j => (φ a ∘ χ) ∘ S' j)ᶜ = univ \ φ a '' (χ '' core S') by
      rw [core_comp, image_comp]; ext; simp]
    exact ⟨hS'.map emb, m', fun j => (reads' j).transfer (S := fun j => χ ∘ S' j) hS' fun γ => transfer γ _⟩
  · -- the detour can be slid away without touching the second knot, so a ball around that knot misses the circle
    obtain ⟨k, hk, same⟩ := slide a _ openΩ Subset.rfl fun _ => trivial_detour ▸ m.diesIn_one _
    obtain ⟨φ', done', agree⟩ := (done a).transfer (.refl all) (.refl _) (.refl _) hS (framed a)
      (compactB.image hk.continuous) <| by
        rintro _ ⟨z, hz, rfl⟩
        refine ⟨⟨trivial, (hk.mono fun _ h => h.1).mem_iff.2 fun bad => apart bad hz⟩, ?_⟩
        change k z ∉ core (T' a)
        rw [← same.core_eq, core_comp]
        exact fun ⟨z', bad, e⟩ => (hT.core_subset bad).1 (k.injective e ▸ hz)
    obtain ⟨V, near, -, -, emb⟩ := done'.exists_nhds
    refine ⟨φ' ∘ k ∘ χ, emb.comp ((((hk.mono (subset_univ _)).isPLEmb.comp hχ).restrict
      (.of_isOpen isOpen_ball (subset_univ _))).codRestrict (subset_univ _) fun z hz =>
        near ⟨_, ⟨z, ball_subset_closedBall (ball_subset_ball one hz), rfl⟩, rfl⟩), fun z hz => ?_⟩
    have fixed : k (χ z) = χ z := hk.apply_eq fun bad => bad.2 ⟨z, hz, rfl⟩
    exact (congrArg φ' fixed).trans (agree _ ⟨z, hz, rfl⟩ ⟨_, CB ⟨z, hz, rfl⟩, fixed⟩)

/-- **Proposition 7.2.** Every group that is put together from blocks like a row of dominoes, as `Π` is, is the group of a
2-knot. -/
theorem Dominoes.isKnotGroup (h : Dominoes G μ) : IsKnotGroup G μ := by
  induction h with
  | block n => exact isKnotGroup_block n
  | @join G₁ G₂ G _ _ _ μ₁ μ₂ c f _ _ dies quot first second =>
    obtain ⟨S₁, h₁⟩ := first
    obtain ⟨S₂, h₂⟩ := second
    obtain ⟨ψ, -, knots⟩ := h₂.exists_swallow (α := Unit) h₁ (.const (Coprod.swap _ _ c)⁻¹) fun _ => by simpa using dies
    exact ⟨_, by simpa using (knots ()).1 G (f.comp (Coprod.swap _ _)) (by simpa using quot.swap)⟩

/-- The boundary of a 3-dimensional cube in `ℝ⁴`. -/
def standardUnknot : Set (R 4) := {y | y 3 = 0 ∧ ‖y‖ = 1 / 2}

/-- **The knots `K_w`, in `ℝ⁴`.** The unknot swallows `K`, with the detour `[u, ν]⁻¹`. -/
theorem IsKnotGroup.exists_knots (h : IsKnotGroup G μ) {u : α → G} (hu : IsComputableWord u) :
    ∃ K : α → Unit → R 3 × R 2 → R 4, Effective (fun a => core (K a)) ∧ ∀ a, IsFramed univ (K a) ∧
      (u a = 1 → ∃ e, IsPLEmb e (ball 0 1) univ ∧ core (K a) = e '' standardUnknot) ∧
      (FreePair (u a) μ → ∃ (H : Type) (_ : Group H) (_ : Marking (core (K a))ᶜ H), ContainsFreeGroup H) := by
  obtain ⟨S, h⟩ := h
  obtain ⟨U, hU, standard⟩ := exists_unknot
  obtain ⟨ψ, hψ, knots⟩ := h.exists_swallow hU ((hu.map inl).commutator (.const (inr (.ofAdd 1)))).inv
    fun a => by simp [commutatorElement_def]
  refine ⟨fun a j => ψ a ∘ U j, by simp only [core_comp]; semilinear, fun a => ?_⟩
  obtain ⟨framed, m, -⟩ := (knots a).1 _ _ (.mk' _)
  refine ⟨framed, fun one => ?_, fun free => ⟨_, _, m, IsQuotientBy.hnn_containsFreeGroup (.mk' _) free⟩⟩
  obtain ⟨e, he, agree⟩ := (knots a).2 (by simp [one, commutatorElement_def])
  exact ⟨e, he, by rw [core_comp, ← agree.image_eq, standard, standardUnknot]⟩

end FourSphere
