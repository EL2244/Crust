import RelationGap.Background.Covers.Lifting
import RelationGap.Background.FundamentalGroup.Cocycles

/-!
# Flat connections

Let Γ be a group. A connection on X is a function τ(x, y) ∈ Γ, of which only the values for y near x matter: it says that
the point (x, g) of X × Γ lies next to (y, g τ(x, y)). It is flat if these instructions are locally consistent. Then they
make X × Γ a covering space of X, and following a path in that cover gives a cocycle, the holonomy.
-/

noncomputable section

open Set Filter Topology

namespace RelationGap

variable {X Z Γ Γ' : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group Γ] [Group Γ'] {τ : X → X → Γ} {A : Set X}

/-- On S, the function `s` follows the instructions of τ along the map `f`. -/
def IsParallel (τ : X → X → Γ) (f : Z → X) (S : Set Z) (s : Z → Γ) : Prop :=
  ∀ z ∈ S, ∀ᶠ w in 𝓝[S] z, s w = s z * τ (f z) (f w)

/-- Near every point of A there is a parallel function. -/
def IsFlat (A : Set X) (τ : X → X → Γ) : Prop :=
  ∀ x ∈ A, ∃ s : X → Γ, ∀ᶠ y in 𝓝[A] x, ∀ᶠ z in 𝓝[A] y, s z = s y * τ y z

theorem IsFlat.apply_self (hτ : IsFlat A τ) {x : X} (hx : x ∈ A) : τ x x = 1 :=
  let ⟨_, hs⟩ := hτ x hx
  left_eq_mul.1 ((hs.self_of_nhdsWithin hx).self_of_nhdsWithin hx)

theorem IsFlat.comp (hτ : IsFlat A τ) (f : C(Z, X)) (hf : ∀ z, f z ∈ A) : IsFlat univ fun z w => τ (f z) (f w) := by
  have near (z : Z) : Tendsto f (𝓝[univ] z) (𝓝[A] f z) :=
    f.continuous.continuousWithinAt.tendsto_nhdsWithin fun z _ => hf z
  intro z _
  obtain ⟨s, hs⟩ := hτ _ (hf z)
  exact ⟨s ∘ f, ((near z).eventually hs).mono fun w hw => (near w).eventually hw⟩

theorem IsFlat.map (hτ : IsFlat A τ) (φ : Γ →* Γ') : IsFlat A fun x y => φ (τ x y) := fun x hx =>
  let ⟨s, hs⟩ := hτ x hx
  ⟨φ ∘ s, hs.mono fun _ h => h.mono fun _ h => (congrArg φ h).trans (φ.map_mul _ _)⟩

/-! ## The covering space of a flat connection -/

/-- The set X × Γ, with the topology that the connection prescribes. -/
@[ext] structure Total (hτ : IsFlat univ τ) where
  base : X
  sheet : Γ

namespace Total

variable {hτ : IsFlat univ τ}

instance : TopologicalSpace (Total hτ) := .mkOfNhds fun e => (𝓝 e.base).map fun y => ⟨y, e.sheet * τ e.base y⟩

theorem nhds_eq (e : Total hτ) : 𝓝 e = (𝓝 e.base).map fun y => ⟨y, e.sheet * τ e.base y⟩ := by
  refine TopologicalSpace.nhds_mkOfNhds _ e (fun e V hV => ?_) fun e V hV => eventually_map.2 ?_
  · simpa [hτ.apply_self] using mem_of_mem_nhds (mem_map.1 hV)
  · obtain ⟨s, hs⟩ := hτ e.base trivial
    simp only [nhdsWithin_univ] at hs
    have near : ∀ᶠ y in 𝓝 e.base, ⟨y, e.sheet * τ e.base y⟩ ∈ V := hV
    filter_upwards [hs, hs.self_of_nhds.eventually_nhds, near.eventually_nhds] with y hy hxy hyV
    refine mem_map.2 ((hy.and (hxy.and hyV)).mono fun z ⟨hyz, hxz, hzV⟩ => ?_)
    rw [hxz, hxy.self_of_nhds, mul_assoc, mul_right_inj] at hyz
    rwa [hyz, ← mul_assoc] at hzV

theorem continuous_iff {g : Z → Total hτ} : Continuous g ↔
    Continuous (fun z => (g z).base) ∧ IsParallel τ (fun z => (g z).base) univ fun z => (g z).sheet := by
  simp only [continuous_iff_continuousAt, IsParallel, mem_univ, true_imp_iff, nhdsWithin_univ, ← forall_and,
    ContinuousAt, nhds_eq]
  refine forall_congr' fun z => ⟨fun h => ⟨fun V hV => h (U := {e | e.base ∈ V}) hV, ?_⟩, fun ⟨h, hs⟩ => ?_⟩
  · exact h.eventually (p := fun e => e.sheet = (g z).sheet * τ (g z).base e.base)
      (eventually_map.2 (.of_forall fun _ => rfl))
  · exact (tendsto_map.comp h).congr' (hs.mono fun w hw => congrArg (Total.mk (g w).base) hw.symm)

variable (hτ) in
def proj : C(Total hτ, X) := ⟨base, (continuous_iff.1 continuous_id).1⟩

variable (hτ) in
theorem isCoveringMap : IsCoveringMap (proj hτ) := fun x => by
  obtain ⟨s, hs⟩ := hτ x trivial
  simp only [nhdsWithin_univ] at hs
  obtain ⟨U, hs, hU, hx⟩ := eventually_nhds_iff.1 hs
  let _ : TopologicalSpace Γ := ⊥
  have : DiscreteTopology Γ := ⟨rfl⟩
  have hval := continuous_iff.1 (continuous_subtype_val (p := (· ∈ proj hτ ⁻¹' U)))
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage ⟨this, U, hx, hU, hU.preimage (proj hτ).continuous,
    { toFun e := (⟨e.1.base, e.2⟩, e.1.sheet * (s e.1.base)⁻¹)
      invFun q := ⟨⟨q.1, q.2 * s q.1⟩, q.1.2⟩
      left_inv e := by simp
      right_inv q := by simp
      continuous_toFun := (hval.1.subtype_mk _).prodMk (continuous_iff_continuousAt.2 fun e => ?_)
      continuous_invFun := (continuous_iff.2 ⟨continuous_fst.subtype_val, fun q _ => ?_⟩).subtype_mk _ }, fun _ => rfl⟩
  · refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [nhdsWithin_univ e ▸ hval.2 e trivial, (hval.1.tendsto e).eventually (hs _ e.2)] with e' h h'
    rw [h, h']
    simp [mul_assoc, proj]
  · rw [nhdsWithin_univ]
    filter_upwards [continuous_snd.tendsto q (mem_nhds_discrete.2 (mem_singleton q.2)),
      (continuous_fst.subtype_val.tendsto q).eventually (hs _ q.1.2)] with q' (h : q'.2 = q.2) h'
    rw [h, h', mul_assoc]

end Total

/-- Over a simply connected space there is a parallel function. -/
theorem IsFlat.exists_parallel [SimplyConnectedSpace Z] [LocallyPathConnectedSpace Z] (hτ : IsFlat A τ) (f : C(Z, X))
    (hf : ∀ z, f z ∈ A) : ∃ s, IsParallel τ f univ s := by
  have z : Z := Classical.arbitrary Z
  obtain ⟨g, hg, -⟩ := (Total.isCoveringMap (hτ.comp f hf)).exists_lift (.id Z) z ⟨z, 1⟩ rfl
  have hbase (z : Z) : (g z).base = z := DFunLike.congr_fun hg z
  have h := (Total.continuous_iff.1 g.continuous).2
  simp only [hbase] at h
  exact ⟨_, h⟩

/-! ## Holonomy -/

open Classical in
/-- The factor by which a parallel function changes along an edge. -/
def holonomy (τ : X → X → Γ) (σ : C(Δ 1, X)) : Γ :=
  epsilon fun g => ∃ s, IsParallel τ σ univ s ∧ s (vertex 1) = s (vertex 0) * g

theorem IsParallel.holonomy_eq {f : C(Z, X)} {S : Set Z} {s : Z → Γ} (hs : IsParallel τ f S s) (σ : C(Δ 1, Z))
    (hσ : ∀ x, σ x ∈ S) : s (σ (vertex 1)) = s (σ (vertex 0)) * holonomy τ (f.comp σ) := by
  have hsσ : IsParallel τ (f.comp σ) univ fun x => s (σ x) := fun x _ =>
    (σ.continuous.continuousWithinAt.tendsto_nhdsWithin fun x _ => hσ x).eventually (hs _ (hσ x))
  obtain ⟨t, ht, h⟩ : ∃ t, IsParallel τ (f.comp σ) univ t ∧ t (vertex 1) = t (vertex 0) * holonomy τ (f.comp σ) :=
    Classical.epsilon_spec (p := fun g => ∃ t, IsParallel τ (f.comp σ) univ t ∧ t (vertex 1) = t (vertex 0) * g)
      ⟨_, _, hsσ, (mul_inv_cancel_left _ _).symm⟩
  have ratio : IsLocallyConstant fun x => s (σ x) * (t x)⁻¹ := (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
    rw [← nhdsWithin_univ]
    filter_upwards [hsσ x trivial, ht x trivial] with y h h'
    rw [h, h']
    simp [mul_assoc]
  rw [mul_inv_eq_iff_eq_mul.1 (ratio.apply_eq_of_preconnectedSpace (vertex 1) (vertex 0)), h]
  simp [mul_assoc]

theorem IsFlat.isCocycle (hτ : IsFlat A τ) : IsCocycle A (holonomy τ) := fun σ hσ => by
  obtain ⟨s, hs⟩ := hτ.exists_parallel σ hσ
  have h (i : Fin 3) := hs.holonomy_eq (face i) fun _ => trivial
  simp only [face_vertex] at h
  have h₀ : s (vertex 2) = s (vertex 1) * _ := h 0
  have h₁ : s (vertex 2) = s (vertex 0) * _ := h 1
  have h₂ : s (vertex 1) = s (vertex 0) * _ := h 2
  rwa [h₁, h₂, mul_assoc, mul_right_inj] at h₀

theorem IsFlat.holonomy_map (hτ : IsFlat univ τ) (φ : Γ →* Γ') (σ : C(Δ 1, X)) :
    holonomy (fun x y => φ (τ x y)) σ = φ (holonomy τ σ) := by
  obtain ⟨s, hs⟩ := hτ.exists_parallel σ fun _ => trivial
  have hφ : IsParallel (fun x y => φ (τ x y)) σ univ fun z => φ (s z) := fun z hz =>
    (hs z hz).mono fun _ h => (congrArg φ h).trans (φ.map_mul _ _)
  have h := hφ.holonomy_eq (.id _) fun _ => trivial
  rw [hs.holonomy_eq (.id _) fun _ => trivial, φ.map_mul] at h
  exact mul_left_cancel h.symm

end RelationGap
