import FourSphere.Surgery.Existence
import FourSphere.Surgery.FundamentalGroup

/-!
# Surgery on 2-spheres, followed by surgery on circles

Surgery on a 2-knot `K` in a ball of `N` gives the connected sum of `N` and the paper's manifold `M(K)`. Every manifold that
we build comes from there by surgery on circles, and we draw these circles in the complement of the knot.
-/
noncomputable section

namespace FourSphere

open Set

variable {ι E F F' G H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coords E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Coords F] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [Coords F']
  [Group G] [Group H]

/-- Surgery on the 2-spheres `S i` and then on the circles `T i` turns `N` into `M`. It stays clear of the set `C`, which `φ`
carries into `M`. -/
def DoubleSurgery (N : Set E) (S : ι → R 3 × R 2 → E) (T : ι → R 2 × R 3 → E) (M : Set F) (C : Set E) (φ : E → F) : Prop :=
  IsFramed N T ∧ ∃ (P : Set (Roomier E 3 2)) (φ₁ : _) (φ₂ : _),
    Surgery N S P (C ∪ core T) φ₁ ∧ Surgery P (fun i => φ₁ ∘ T i) M (φ₁ '' C) φ₂ ∧ φ = φ₂ ∘ φ₁

variable [Finite ι] {N C D : Set E} {S : ι → R 3 × R 2 → E} {T T' : ι → R 2 × R 3 → E} {M : Set F} {M' : Set F'}
  {φ : E → F} {φ' : E → F'}

theorem IsFramed.exists_doubleSurgery (hS : IsFramed N S) (hT : IsFramed (N \ core S) T) (hN : IsSemilinear N)
    (compact : IsCompact C) (sub : C ⊆ (N \ core S) \ core T) :
    ∃ (M : Set (Roomier (Roomier E 3 2) 2 3)) (φ : _), DoubleSurgery N S T M C φ := by
  have hT' := hT.enlarge (.diff hS.isCompact_core.isClosed)
  obtain ⟨P, φ₁, first⟩ := hS.exists_surgery hN (compact.union hT.isCompact_core).isClosed
    (union_subset (fun _ hz => (sub hz).1) hT.core_subset)
  obtain ⟨V, near, isOpen, -, emb⟩ := first.exists_nhds
  obtain ⟨nearC, nearT⟩ := union_subset_iff.1 near
  obtain ⟨M, φ₂, second⟩ := ((hT'.restrict isOpen nearT).map emb).exists_surgery first.isSemilinear
    (compact.image_of_continuousOn (emb.continuousOn.mono nearC)).isClosed <| by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨emb.mapsTo (nearC hz), by rw [core_comp, emb.mem_image_iff nearT (nearC hz)]; exact (sub hz).2⟩
  exact ⟨M, _, hT', P, φ₁, φ₂, first, second, rfl⟩

namespace DoubleSurgery

theorem map {g : F → F'} (h : DoubleSurgery N S T M C φ) (hg : IsPLEquiv g M M') : DoubleSurgery N S T M' C (g ∘ φ) := by
  obtain ⟨hT, P, φ₁, φ₂, first, second, rfl⟩ := h
  exact ⟨hT, P, φ₁, _, first, second.map hg, rfl⟩

/-- The surgeries stay clear of a neighbourhood of `C`, and embed it in the result. -/
theorem exists_nhds (h : DoubleSurgery N S T M C φ) :
    ∃ V, C ⊆ V ∧ IsOpenIn V N ∧ DoubleSurgery N S T M V φ ∧ IsPLEmb φ V M := by
  obtain ⟨hT, P, φ₁, φ₂, first, second, rfl⟩ := h
  obtain ⟨V₁, near₁, open₁, first, emb₁⟩ := first.exists_nhds
  obtain ⟨V₂, near₂, open₂, second, emb₂⟩ := second.exists_nhds
  have isOpen := isOpenIn_preimage emb₁.continuousOn emb₁.mapsTo open₂
  exact ⟨φ₁ ⁻¹' V₂ ∩ V₁, fun z hz => ⟨near₂ ⟨z, hz, rfl⟩, near₁ (.inl hz)⟩, isOpen.trans open₁,
    ⟨hT, P, φ₁, φ₂, first.mono (union_subset inter_subset_right fun _ hz => near₁ (.inr hz)),
      second.mono (by rintro _ ⟨z, hz, rfl⟩; exact hz.1), rfl⟩,
    emb₂.comp ((emb₁.restrict isOpen).codRestrict open₂.subset fun _ hz => hz.1)⟩

/-- The result does not change when a homeomorphism that fixes the spheres moves the circles. -/
theorem unique {k : E → E} (h : DoubleSurgery N S T M C φ) (h' : DoubleSurgery N S T' M' D φ') (hk : IsPLEquiv k N N)
    (spheres : SameGerm (fun i => k ∘ S i) S) (circles : SameGerm (fun i => k ∘ T i) T') :
    ∃ g, IsPLEquiv g M M' ∧ ∀ z ∈ C, k z ∈ D → g (φ z) = φ' (k z) := by
  obtain ⟨hT, P, φ₁, φ₂, first, second, rfl⟩ := h
  obtain ⟨-, P', φ₁', φ₂', first', second', rfl⟩ := h'
  obtain ⟨V, near, isOpen, first, -⟩ := first.exists_nhds
  obtain ⟨V', near', isOpen', first', -⟩ := first'.exists_nhds
  obtain ⟨g₁, hg₁, eq₁⟩ := first.unique first' hk spheres
  have same := hT.sameGerm (f := g₁ ∘ φ₁) (g := φ₁' ∘ k) (isOpen.inter (isOpenIn_preimage hk.continuousOn hk.mapsTo isOpen'))
    (fun z hz => ⟨near (.inr hz), near' (.inr (by rw [← circles.core_eq, core_comp]; exact ⟨z, hz, rfl⟩)),
      hT.core_subset hz⟩) fun z hz => eq₁ z hz.1 hz.2.1
  obtain ⟨g, hg, eq⟩ := second.unique second' hg₁ (same.trans (circles.map φ₁'))
  refine ⟨g, hg, fun z hz hz' => ?_⟩
  have eq₁ := eq₁ z (near (.inl hz)) (near' (.inl hz'))
  exact (eq _ ⟨z, hz, rfl⟩ ⟨_, hz', eq₁.symm⟩).trans (congrArg φ₂' eq₁)

/-- So surgery on the moved circles gives the very same space, and can stay clear of any compact set that it may. -/
theorem transfer {k : E → E} (h : DoubleSurgery N S T M C φ) (hk : IsPLEquiv k N N)
    (spheres : SameGerm (fun i => k ∘ S i) S) (circles : SameGerm (fun i => k ∘ T i) T') (hS : IsFramed N S)
    (hT' : IsFramed (N \ core S) T') (compact : IsCompact D) (sub : D ⊆ (N \ core S) \ core T') :
    ∃ φ', DoubleSurgery N S T' M D φ' ∧ ∀ z ∈ C, k z ∈ D → φ' (k z) = φ z := by
  obtain ⟨M', φ', h'⟩ := hS.exists_doubleSurgery hT' hk.source compact sub
  obtain ⟨g, hg, eq⟩ := h.unique h' hk spheres circles
  obtain ⟨g', hg', left, -⟩ := hg.symm
  obtain ⟨V, near, -, -, emb⟩ := h.exists_nhds
  exact ⟨_, h'.map hg', fun z hz hz' => by rw [Function.comp, ← eq z hz hz', left _ (emb.mapsTo (near hz))]⟩

/-- The fundamental group of the result is that of the complement of the spheres, with the circles as relators. -/
theorem exists_marking (h : DoubleSurgery N S T M C φ) (sub : D ⊆ C) {X : Set E} (hX : X = (N \ D) \ core S)
    (m : Marking X G) {c : ι → G} (cores : ∀ i, m.ReadsCore (T i) (c i)) {f : G →* H} (quot : IsQuotientBy f (range c)) :
    ∃ m' : Marking (M \ φ '' D) H, ∀ γ g, (∀ t, γ t ∈ C) → m.Reads γ g → m'.Reads (φ ∘ γ) (f g) := by
  obtain ⟨-, P, φ₁, φ₂, first, second, rfl⟩ := h
  subst hX
  obtain ⟨m₁, reads₁⟩ := first.exists_marking_of_spheres (sub.trans subset_union_left) m
  obtain ⟨m₂, reads₂⟩ := second.exists_marking_of_circles (image_mono sub) m₁
    (fun i => reads₁ _ _ (fun t => .inr ⟨i, _, norm_circle t, rfl⟩) (cores i)) quot
  rw [image_comp]
  exact ⟨m₂, fun γ g mem reads => reads₂ _ _ (fun t => ⟨_, mem t, rfl⟩) (reads₁ γ g (fun t => .inl (mem t)) reads)⟩

end DoubleSurgery

end FourSphere
