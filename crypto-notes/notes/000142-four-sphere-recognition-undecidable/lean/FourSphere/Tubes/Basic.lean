import FourSphere.Tubes.Defs
import FourSphere.Semilinear.Tactic

/-!
# PL embeddings, moves and framed spheres: the basic facts
-/
namespace FourSphere

open Set Metric

variable {ι E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coords E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Coords F] [NormedAddCommGroup H] [NormedSpace ℝ H] [Coords H] {p q : ℕ}

/-! ## PL embeddings -/

namespace IsPLEmb

variable {f : E → F} {g : F → H} {A A' : Set E} {N N' : Set F} {P : Set H}

theorem inclusion (h : IsOpenIn A' A) : IsPLEmb id A' A := ⟨.inclusion h, by semilinear⟩

theorem comp (hg : IsPLEmb g N P) (hf : IsPLEmb f A N) : IsPLEmb (g ∘ f) A P :=
  ⟨hg.1.comp hf.1, by semilinear⟩

theorem restrict (h : IsPLEmb f A N) (hA : IsOpenIn A' A) : IsPLEmb f A' N := ⟨h.1.restrict hA, h.2⟩

theorem enlarge (h : IsPLEmb f A N) (hN : IsOpenIn N N') : IsPLEmb f A N' := ⟨h.1.enlarge hN, h.2⟩

theorem codRestrict (h : IsPLEmb f A N) (sub : N' ⊆ N) (maps : MapsTo f A N') : IsPLEmb f A N' :=
  ⟨h.1.codRestrict sub maps, h.2⟩

theorem exists_inverse (h : IsPLEmb f A N) (hA : IsSemilinear A) : ∃ g, IsPLEmb g (f '' A) A ∧ ∀ x ∈ A, g (f x) = x :=
  have left (x) := inverseOn_apply h.injOn (x := x)
  ⟨inverseOn f A, ⟨h.1.inverse left, by semilinear⟩, left⟩

end IsPLEmb

/-- A PL homeomorphism, with rational data, from `X` onto `Y`. -/
structure IsPLEquiv (f : E → F) (X : Set E) (Y : Set F) : Prop extends IsPLEmb f X Y where
  source : IsSemilinear X
  image_eq : f '' X = Y

namespace IsPLEquiv

variable {f : E → F} {X X' : Set E} {Y : Set F} {Z : Set H}

theorem target (h : IsPLEquiv f X Y) : IsSemilinear Y := by
  rw [← h.image_eq]; semilinear

theorem refl (h : IsSemilinear X) : IsPLEquiv id X X := ⟨.inclusion (.refl X), h, image_id X⟩

theorem comp {g : F → H} (hg : IsPLEquiv g Y Z) (hf : IsPLEquiv f X Y) : IsPLEquiv (g ∘ f) X Z :=
  ⟨hg.1.comp hf.1, hf.source, by rw [image_comp, hf.image_eq, hg.image_eq]⟩

theorem symm (h : IsPLEquiv f X Y) : ∃ g, IsPLEquiv g Y X ∧ (∀ x ∈ X, g (f x) = x) ∧ ∀ y ∈ Y, f (g y) = y := by
  obtain ⟨g, hg, left⟩ := h.exists_inverse h.source
  obtain rfl := h.image_eq
  refine ⟨g, ⟨hg, h.target, Subset.antisymm hg.isOpenIn_image.subset fun x hx => ⟨_, ⟨x, hx, rfl⟩, left x hx⟩⟩, left, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [left x hx]

/-- The restriction to any semilinear subset. -/
theorem subset (h : IsPLEquiv f X Y) (sub : X' ⊆ X) (hX : IsSemilinear X') : IsPLEquiv f X' (f '' X') :=
  ⟨⟨h.restrictPreimage (by rintro _ ⟨x, hx, rfl⟩; exact h.mapsTo (sub hx)) fun x =>
    ⟨fun hx => ⟨sub hx, x, hx, rfl⟩, fun hx => (h.mem_image_iff sub hx.1).1 hx.2⟩, h.isSemilinear⟩, hX, rfl⟩

theorem of_inverse {g : F → E} (hX : IsSemilinear X) (hf : IsSemilinearMap f) (cf : ContinuousOn f X)
    (cg : ContinuousOn g Y) (maps : MapsTo f X Y) (maps' : MapsTo g Y X) (left : ∀ x ∈ X, g (f x) = x)
    (right : ∀ y ∈ Y, f (g y) = y) : IsPLEquiv f X Y :=
  ⟨⟨.of_inverse cf cg maps maps' left right (.refl Y), hf⟩, hX,
    Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; exact maps hx) fun y hy => ⟨g y, maps' hy, right y hy⟩⟩

end IsPLEquiv

/-! ## Moves -/

namespace IsMove

variable {Ω Ω' : Set E} {h k : Equiv.Perm E}

theorem one : IsMove Ω 1 :=
  ⟨by semilinear, continuous_id, continuous_id, ∅, isCompact_empty, empty_subset _,
    fun _ _ => rfl⟩

theorem mul (hh : IsMove Ω h) (hk : IsMove Ω k) : IsMove Ω (h * k) := by
  obtain ⟨C, hC, sub, fix⟩ := hh.support
  obtain ⟨D, hD, sub', fix'⟩ := hk.support
  exact ⟨by semilinear, hh.continuous.comp hk.continuous, hk.continuous_symm.comp hh.continuous_symm, C ∪ D, hC.union hD,
    union_subset sub sub', fun x hx => (congrArg h (fix' x fun h => hx (.inr h))).trans (fix x fun h => hx (.inl h))⟩

theorem inv (hh : IsMove Ω h) : IsMove Ω h⁻¹ := by
  obtain ⟨C, hC, sub, fix⟩ := hh.support
  exact ⟨by semilinear, hh.continuous_symm, hh.continuous, C, hC, sub, fun x hx => h.symm_apply_eq.2 (fix x hx).symm⟩

theorem mono (hh : IsMove Ω h) (sub : Ω ⊆ Ω') : IsMove Ω' h :=
  { hh with support := hh.support.imp fun _ h => ⟨h.1, h.2.1.trans sub, h.2.2⟩ }

theorem apply_eq (hh : IsMove Ω h) {x : E} (hx : x ∉ Ω) : h x = x :=
  let ⟨_, _, sub, fix⟩ := hh.support
  fix x fun h => hx (sub h)

theorem mem_iff (hh : IsMove Ω h) {x : E} : h x ∈ Ω ↔ x ∈ Ω :=
  ⟨fun hx => by_contra fun no => no (hh.apply_eq no ▸ hx),
    fun hx => by_contra fun no => no ((h.injective (hh.apply_eq no)).symm ▸ hx)⟩

theorem isPLEmb (hh : IsMove Ω h) : IsPLEmb h Ω Ω :=
  ⟨.of_inverse hh.continuous.continuousOn hh.continuous_symm.continuousOn (fun _ => hh.mem_iff.2)
    (fun _ => hh.inv.mem_iff.2) (fun _ _ => h.symm_apply_apply _) (fun _ _ => h.apply_symm_apply _) (.refl Ω),
    hh.isSemilinear⟩

theorem isPLEquiv (hh : IsMove Ω h) (hΩ : IsSemilinear Ω) : IsPLEquiv h Ω Ω :=
  ⟨hh.isPLEmb, hΩ, Subset.antisymm hh.isPLEmb.isOpenIn_image.subset fun _ hx =>
    ⟨_, hh.inv.mem_iff.2 hx, h.apply_symm_apply _⟩⟩

end IsMove

/-! ## Tubes -/

/-- The product of the unit sphere of `R p` and the closed ball of radius `r` in `R q`. -/
def closedTube (r : ℝ) : Set (R p × R q) := {a | ‖a.1‖ = 1 ∧ ‖a.2‖ ≤ r}

variable {r s : ℝ}

theorem tube_mono (h : s ≤ r) : (tube s : Set (R p × R q)) ⊆ tube r := fun _ ha => ⟨ha.1, ha.2.trans_le h⟩

theorem tube_subset_closedTube : (tube r : Set (R p × R q)) ⊆ closedTube r := fun _ ha => ⟨ha.1, ha.2.le⟩

theorem closedTube_subset_tube (h : s < r) : (closedTube s : Set (R p × R q)) ⊆ tube r :=
  fun _ ha => ⟨ha.1, ha.2.trans_lt h⟩

theorem mem_tube_zero {x : R p} (hx : ‖x‖ = 1) (hr : 0 < r) : (x, (0 : R q)) ∈ tube r := ⟨hx, by simpa using hr⟩

theorem isOpenIn_tube (h : s ≤ r) : IsOpenIn (tube s : Set (R p × R q)) (tube r) :=
  ⟨{a | ‖a.2‖ < s}, isOpen_lt (by fun_prop) continuous_const,
    Set.ext fun _ => ⟨fun ha => ⟨ha.2, tube_mono h ha⟩, fun ha => ⟨ha.2.1, ha.1⟩⟩⟩

theorem isCompact_closedTube : IsCompact (closedTube r : Set (R p × R q)) := by
  rw [show (closedTube r : Set (R p × R q)) = sphere 0 1 ×ˢ closedBall 0 r by ext; simp [closedTube]]
  exact (isCompact_sphere _ _).prod (isCompact_closedBall _ _)

/-- Every neighbourhood of the core contains a thin tube. -/
theorem exists_tube_subset {V : Set (R p × R q)} (hV : IsOpen V) (h : ∀ x, ‖x‖ = 1 → (x, 0) ∈ V) :
    ∃ r > 0, tube r ⊆ V := by
  obtain ⟨r, pos, near⟩ := Metric.eventually_nhds_iff.1 <|
    (isCompact_sphere (0 : R p) 1).eventually_forall_of_forall_eventually (x₀ := (0 : R q)) (P := fun y x => (x, y) ∈ V)
      fun x hx => (hV.preimage continuous_swap).mem_nhds (h x (mem_sphere_zero_iff_norm.1 hx))
  exact ⟨r, pos, fun a ha => near (by simpa using ha.2) a.1 (mem_sphere_zero_iff_norm.2 ha.1)⟩

/-! ## Framed spheres -/

variable {N N' V : Set E} {P : Set F} {T T' T'' : ι → R p × R q → E} {f : E → F}

theorem FramedAt.mono (h : FramedAt N T r) (pos : 0 < s) (le : s ≤ r) : FramedAt N T s :=
  ⟨pos, fun i => (h.emb i).restrict (isOpenIn_tube le),
    fun i j a ha b hb => h.disjoint i j a (tube_mono le ha) b (tube_mono le hb)⟩

theorem FramedAt.map (h : FramedAt N T r) (hf : IsPLEmb f N P) : FramedAt P (fun i => f ∘ T i) r :=
  ⟨h.pos, fun i => hf.comp (h.emb i),
    fun i j a ha b hb e => h.disjoint i j a ha b hb (hf.injOn ((h.emb i).mapsTo ha) ((h.emb j).mapsTo hb) e)⟩

theorem FramedAt.codRestrict (h : FramedAt N T r) (sub : N' ⊆ N) (maps : ∀ i, MapsTo (T i) (tube r) N') :
    FramedAt N' T r := { h with emb := fun i => (h.emb i).codRestrict sub (maps i) }

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [Coords E] [NormedAddCommGroup F] [NormedSpace ℝ F] [Coords F] in
theorem core_comp (f : E → F) (T : ι → R p × R q → E) : core (fun i => f ∘ T i) = f '' core T := by
  ext z
  exact ⟨by rintro ⟨i, x, hx, rfl⟩; exact ⟨_, ⟨i, x, hx, rfl⟩, rfl⟩,
    by rintro ⟨_, ⟨i, x, hx, rfl⟩, rfl⟩; exact ⟨i, x, hx, rfl⟩⟩

/-- Finitely many positive numbers have a positive lower bound. -/
theorem exists_pos_le [Finite ι] {r : ι → ℝ} (pos : ∀ i, 0 < r i) : ∃ s > 0, ∀ i, s ≤ r i :=
  (Filter.eventually_all.2 fun i => eventually_le_nhds (pos i)).exists_gt

namespace IsFramed

theorem isSemilinear (h : IsFramed N T) (i : ι) : IsSemilinearMap (T i) := let ⟨_, h⟩ := h; (h.emb i).isSemilinear

theorem map (h : IsFramed N T) (hf : IsPLEmb f N P) : IsFramed P fun i => f ∘ T i := h.imp fun _ h => h.map hf

theorem enlarge (h : IsFramed N T) (hN : IsOpenIn N N') : IsFramed N' T := h.map (.inclusion hN)

theorem core_subset (h : IsFramed N T) : core T ⊆ N := by
  obtain ⟨r, h⟩ := h
  rintro _ ⟨i, x, hx, rfl⟩
  exact (h.emb i).mapsTo (mem_tube_zero hx h.pos)

theorem isCompact_core [Finite ι] (h : IsFramed N T) : IsCompact (core T) := by
  obtain ⟨r, h⟩ := h
  rw [show core T = ⋃ i, T i '' closedTube 0 by ext; simp [core, closedTube, and_assoc]]
  exact isCompact_iUnion fun i =>
    isCompact_closedTube.image_of_continuousOn ((h.emb i).continuousOn.mono (closedTube_subset_tube h.pos))

/-- Framed spheres are framed in every open set that contains their cores. -/
theorem restrict [Finite ι] (h : IsFramed N T) (hV : IsOpenIn V N) (sub : core T ⊆ V) : IsFramed V T := by
  obtain ⟨r, h⟩ := h
  have thin (i) : ∃ s > 0, ∀ a ∈ tube s, a ∈ tube r → T i a ∈ V := by
    obtain ⟨U, hU, eq⟩ := isOpenIn_preimage (h.emb i).continuousOn (h.emb i).mapsTo hV
    obtain ⟨s, pos, le⟩ := exists_tube_subset hU fun x hx =>
      ((Set.ext_iff.1 eq (x, 0)).1 ⟨sub ⟨i, x, hx, rfl⟩, mem_tube_zero hx h.pos⟩).1
    exact ⟨s, pos, fun a ha har => (eq.symm.subset ⟨le ha, har⟩).1⟩
  choose s pos mem using thin
  obtain ⟨t, ht, le⟩ := exists_pos_le pos
  exact ⟨min t r, (h.mono (lt_min ht h.pos) (min_le_right ..)).codRestrict hV.subset fun i a ha =>
    mem i a (tube_mono ((min_le_left ..).trans (le i)) ha) (tube_mono (min_le_right ..) ha)⟩

theorem congr (h : IsFramed N T) (same : SameGerm T T') (hT' : ∀ i, IsSemilinearMap (T' i)) : IsFramed N T' := by
  obtain ⟨r, h⟩ := h
  obtain ⟨s, pos, eq⟩ := same
  have h := h.mono (lt_min pos h.pos) (min_le_right ..)
  have eq (i) := (eq i).mono (tube_mono (min_le_left s r))
  exact ⟨_, h.pos, fun i => ⟨(h.emb i).congr (eq i), hT' i⟩,
    fun i j a ha b hb e => h.disjoint i j a ha b hb (by rw [eq i ha, eq j hb, e])⟩

/-- Two maps that agree near the cores give the same germs. -/
theorem sameGerm [Finite ι] {F : Type} {f g : E → F} (h : IsFramed N T) (hV : IsOpenIn V N) (sub : core T ⊆ V)
    (eq : EqOn f g V) : SameGerm (fun i => f ∘ T i) fun i => g ∘ T i :=
  let ⟨r, h⟩ := h.restrict hV sub
  ⟨r, h.pos, fun i _ ha => eq ((h.emb i).mapsTo ha)⟩

end IsFramed

/-- A move of the complement of some spheres fixes their framings. -/
theorem IsMove.sameGerm [Finite ι] {Ω : Set E} {k : Equiv.Perm E} (hk : IsMove Ω k) (h : IsFramed N T)
    (sub : Ω ⊆ (core T)ᶜ) : SameGerm (fun i => k ∘ T i) T :=
  let ⟨_, hC, inside, fix⟩ := hk.support
  h.sameGerm (g := id) (.diff hC.isClosed) (fun _ hz => ⟨h.core_subset hz, fun bad => sub (inside bad) hz⟩)
    fun z hz => fix z hz.2

namespace SameGerm

variable {E F : Type} {T T' T'' : ι → R p × R q → E}

theorem refl (T : ι → R p × R q → E) : SameGerm T T := ⟨1, one_pos, fun _ _ _ => rfl⟩

theorem symm (h : SameGerm T T') : SameGerm T' T := h.imp fun _ h => ⟨h.1, fun i => (h.2 i).symm⟩

theorem trans : SameGerm T T' → SameGerm T' T'' → SameGerm T T''
  | ⟨r, hr, h⟩, ⟨s, hs, h'⟩ => ⟨min r s, lt_min hr hs, fun i _ ha =>
    (h i (tube_mono (min_le_left ..) ha)).trans (h' i (tube_mono (min_le_right ..) ha))⟩

theorem map (h : SameGerm T T') (f : E → F) : SameGerm (fun i => f ∘ T i) fun i => f ∘ T' i :=
  h.imp fun _ h => ⟨h.1, fun i _ ha => congrArg f (h.2 i ha)⟩

theorem core_eq (h : SameGerm T T') : core T = core T' := by
  obtain ⟨r, pos, eq⟩ := h
  ext z
  exact exists_congr fun i => exists_congr fun x => and_congr_right fun hx => by rw [eq i (mem_tube_zero hx pos)]

end SameGerm

end FourSphere
