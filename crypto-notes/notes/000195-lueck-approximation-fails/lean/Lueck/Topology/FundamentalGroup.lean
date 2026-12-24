import Lueck.Definitions.Covers
import Lueck.Topology.CoveringSpace

/-!
# The fundamental group of a model

Lifting a path to the covering space of a cocycle gives an element of the group, its holonomy. For a short path, one
that stays near a face, this is the label of an edge, and every path is a product of short ones. If the labels present
the group, then a loop can be recovered from its holonomy, because a short path is determined up to homotopy by its
ends.
-/

noncomputable section

namespace Lueck

variable {X : Type} [TopologicalSpace X] {x y z : X}

/-- Every path is a product of paths that stay in one member of a given family of neighbourhoods. -/
theorem short_path_induction {U : X → Set X} (hU : ∀ x, U x ∈ nhds x)
    {P : ∀ {x y : X}, Path.Homotopic.Quotient x y → Prop}
    (short : ∀ {x y} z (γ : Path x y), (∀ t, γ t ∈ U z) → P (.mk γ))
    (trans : ∀ {x y z : X} (γ : Path.Homotopic.Quotient x y) (δ : Path.Homotopic.Quotient y z),
      P γ → P δ → P (γ.trans δ))
    {x y : X} (γ : Path.Homotopic.Quotient x y) : P γ := by
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective γ
  have piece {a b z} (h : Set.uIcc a b ⊆ γ ⁻¹' U z) : P (.mk (γ.subpath a b)) :=
    short z _ (Set.range_subset_iff.1 (by rwa [γ.range_subpath, Set.image_subset_iff]))
  have whole : P (.mk (γ.subpath 0 1)) := by
    refine PreconnectedSpace.induction₂' (fun a b => P (.mk (γ.subpath a b))) (fun a => ?_) ⟨fun a b c h h' => ?_⟩ 0 1
    · filter_upwards [Set.ordConnectedComponent_mem_nhds.2 (γ.continuous.continuousAt (hU (γ a)))] with b hb
      exact ⟨piece hb, piece ((Set.uIcc_comm b a).subset.trans hb)⟩
    · rw [← Path.Homotopic.Quotient.eq.2 ⟨Path.Homotopy.subpathTransSubpath γ a b c⟩]
      exact trans _ _ h h'
  rw [γ.subpath_zero_one] at whole
  obtain ⟨f, rfl, rfl⟩ := γ
  exact whole

/-- The loops that come from a covering space are those whose lifts close up. -/
theorem mem_range_mapOfEq {E : Type} [TopologicalSpace E] {p : E → X} (cov : IsCoveringMap p) (e : p ⁻¹' {x})
    (γ : FundamentalGroup X x) :
    γ ∈ (FundamentalGroup.mapOfEq ⟨p, cov.continuous⟩ e.2).range ↔ cov.monodromy γ e = e := by
  constructor
  · rintro ⟨δ, rfl⟩
    refine (congrArg (cov.monodromy · e) (FundamentalGroup.mapOfEq_apply ..)).trans (cov.monodromy_eq_of_map_eq δ ?_)
    obtain ⟨δ⟩ := δ
    rfl
  · refine fun h => ⟨(cov.liftPathQuotient γ e).cast rfl (congrArg Subtype.val h.symm), ?_⟩
    refine (FundamentalGroup.mapOfEq_apply ..).trans ?_
    rw [Path.Homotopic.Quotient.map_cast, cov.map_liftPathQuotient]
    obtain ⟨γ⟩ := γ
    rfl

/-- Routes from `x₀` to all the points close up every path to a loop. -/
theorem exists_loop {x₀ : X} (route : ∀ x, Path.Homotopic.Quotient x₀ x) :
    ∃ loop : ∀ {x y : X}, Path.Homotopic.Quotient x y → (FundamentalGroup X x₀)ᵐᵒᵖ,
      (∀ {x y z} (γ : Path.Homotopic.Quotient x y) (δ : Path.Homotopic.Quotient y z),
        loop (γ.trans δ) = loop γ * loop δ) ∧
      ∀ {x y} (γ : Path.Homotopic.Quotient x y), loop γ = 1 ↔ (route x).trans γ = route y := by
  refine ⟨fun {x y} γ => .op (.fromPath (((route x).trans γ).trans (route y).symm)),
    fun {x y z} γ δ => ?_, fun {x y} γ => ?_⟩
  · refine congrArg MulOpposite.op (show Path.Homotopic.Quotient.trans _ _ =
      (((route x).trans γ).trans (route y).symm).trans (((route y).trans δ).trans (route z).symm) by grind)
  · refine (MulOpposite.op_eq_one_iff _).trans (show ((route x).trans γ).trans (route y).symm = .refl x₀ ↔ _ from ?_)
    exact ⟨fun h => by simpa using congrArg (·.trans (route y)) h, fun h => by simp [h]⟩

namespace Model

variable {V Γ Q : Type} {K : AbstractSimplicialComplex V} [Group Γ] [Group Q] (m : Model K X) {s : Finset V} {u : V}

/-! ## Short paths -/

theorem isSimplyConnected (hs : s ∈ K) : IsSimplyConnected (m.near s) :=
  have := m.contractible s hs
  SimplyConnectedSpace.ofContractible _

theorem joinedIn (hs : s ∈ K) (hx : x ∈ m.near s) (hy : y ∈ m.near s) : JoinedIn (m.near s) x y :=
  (m.isSimplyConnected hs).isPathConnected.joinedIn x hx y hy

/-- A point at the vertex `u`. -/
def point (u : V) : X := (m.isSimplyConnected (K.singleton_mem u)).nonempty.some

theorem point_mem (hu : u ∈ s) : m.point u ∈ m.near s :=
  Finset.Subset.trans (m.isSimplyConnected (K.singleton_mem u)).nonempty.some_mem (Finset.singleton_subset_iff.2 hu)

@[simp] theorem vertex_point (u : V) : m.vertex (m.point u) = u :=
  Finset.mem_singleton.1 (m.point_mem (Finset.mem_singleton_self u) (m.vertex_mem _))

include m in
theorem pathConnectedSpace {o : V} (adjacent : ∀ v, Spans K {o, v}) : PathConnectedSpace X := by
  have joined (x : X) : Joined (m.point o) x :=
    let ⟨s, hs, sub⟩ := adjacent (m.vertex x)
    (m.joinedIn hs (m.point_mem (sub (.inl rfl))) (m.point_mem (sub (.inr rfl)))).joined.trans
      (m.joinedIn (m.carrier_mem x) (m.point_mem (m.vertex_mem x)) (Finset.Subset.refl _)).joined
  exact ⟨⟨m.point o⟩, fun x y => (joined x).symm.trans (joined y)⟩

section Link

variable [PathConnectedSpace X]

/-- All the short paths between two points are homotopic, since they are homotopic to one near the smallest face that
contains both carriers. -/
theorem exists_link (x y : X) :
    ∃ link : Path.Homotopic.Quotient x y, ∀ s ∈ K, ∀ γ : Path x y, (∀ t, γ t ∈ m.near s) → .mk γ = link := by
  classical
  have least {s} (γ : Path x y) (h : ∀ t, γ t ∈ m.near s) : m.carrier x ∪ m.carrier y ⊆ s :=
    Finset.union_subset (γ.source ▸ h 0) (γ.target ▸ h 1)
  by_cases face : m.carrier x ∪ m.carrier y ∈ K
  · obtain ⟨δ, hδ⟩ := m.joinedIn (x := x) (y := y) face Finset.subset_union_left Finset.subset_union_right
    refine ⟨.mk δ, fun s hs γ hγ => ?_⟩
    have := m.contractible s hs
    let restrict (ε : Path x y) (h : ∀ t, ε t ∈ m.near s) :
        Path (X := m.near s) ⟨x, γ.source ▸ hγ 0⟩ ⟨y, γ.target ▸ hγ 1⟩ :=
      ⟨⟨fun t => ⟨ε t, h t⟩, by fun_prop⟩, Subtype.ext ε.source, Subtype.ext ε.target⟩
    exact Path.Homotopic.Quotient.eq.2 <| (SimplyConnectedSpace.paths_homotopic (restrict γ hγ)
      (restrict δ fun t => Finset.Subset.trans (hδ t) (least γ hγ))).map ⟨Subtype.val, continuous_subtype_val⟩
  · exact ⟨.mk (PathConnectedSpace.somePath x y), fun s hs γ hγ =>
      (face ((K.isRelLowerSet_faces hs).2 (least γ hγ) ⟨_, Finset.mem_union_left _ (m.vertex_mem x)⟩)).elim⟩

/-- The class of the short paths from `x` to `y`, if there are any. -/
def link (x y : X) : Path.Homotopic.Quotient x y := (m.exists_link x y).choose

theorem mk_eq_link (hs : s ∈ K) {γ : Path x y} (h : ∀ t, γ t ∈ m.near s) : Path.Homotopic.Quotient.mk γ = m.link x y :=
  (m.exists_link x y).choose_spec s hs γ h

theorem link_trans (hs : s ∈ K) (hx : x ∈ m.near s) (hy : y ∈ m.near s) (hz : z ∈ m.near s) :
    (m.link x y).trans (m.link y z) = m.link x z := by
  obtain ⟨γ, hγ⟩ := m.joinedIn hs hx hy
  obtain ⟨δ, hδ⟩ := m.joinedIn hs hy hz
  rw [← m.mk_eq_link hs hγ, ← m.mk_eq_link hs hδ]
  refine m.mk_eq_link hs (γ := γ.trans δ) (Set.range_subset_iff.1 ?_)
  rw [Path.trans_range]
  exact Set.union_subset (Set.range_subset_iff.2 hγ) (Set.range_subset_iff.2 hδ)

end Link

/-! ## Holonomy -/

section Holonomy

variable [TopologicalSpace Γ] [DiscreteTopology Γ] [TopologicalSpace Q] [DiscreteTopology Q] (ℓ : Cocycle K Γ)
  (γ : Path.Homotopic.Quotient x y) (δ : Path.Homotopic.Quotient y z)

/-- The points of the covering space above `x`. -/
def fibre (x : X) : Γ ≃ (m.bundle ℓ).proj ⁻¹' {x} where
  toFun g := ⟨⟨x, g⟩, rfl⟩
  invFun e := e.1.snd
  right_inv := by rintro ⟨e, rfl⟩; rfl

/-- The sheet on which the lift of `γ` ends, if it starts on the sheet `g`. -/
def endSheet (g : Γ) : Γ := (m.fibre ℓ y).symm ((m.isCoveringMap ℓ).monodromy γ (m.fibre ℓ x g))

theorem endSheet_trans (g : Γ) : m.endSheet ℓ (γ.trans δ) g = m.endSheet ℓ δ (m.endSheet ℓ γ g) := by
  simp only [endSheet, IsCoveringMap.monodromy_trans_apply, Equiv.apply_symm_apply]

theorem endSheet_short (hs : s ∈ K) {γ : Path x y} (h : ∀ t, γ t ∈ m.near s) (g : Γ) :
    m.endSheet ℓ (.mk γ) g = g * ℓ.label (m.vertex x) (m.vertex y) := by
  have hx : m.vertex x ∈ s := (γ.source ▸ h 0 : x ∈ m.near s) (m.vertex_mem x)
  have lifted : (fun t => m.lift ℓ g (m.vertex x) (γ t)) = (m.isCoveringMap ℓ).liftPath γ ⟨x, g⟩ γ.source :=
    ((m.isCoveringMap ℓ).eq_liftPath_iff _).2
      ⟨(m.isOpenEmbedding_lift ℓ g hs hx).continuous.comp (γ.continuous.subtype_mk h), rfl,
        by rw [γ.source, lift, ℓ.label_self, mul_one]⟩
  refine (Equiv.symm_apply_eq _).2 (Subtype.ext ((congrFun lifted 1).symm.trans ?_))
  exact congrArg (m.lift ℓ g (m.vertex x)) γ.target

/-- The product of the labels along a path. -/
def holonomy : Γ := m.endSheet ℓ γ 1

theorem holonomy_short (hs : s ∈ K) {γ : Path x y} (h : ∀ t, γ t ∈ m.near s) :
    m.holonomy ℓ (.mk γ) = ℓ.label (m.vertex x) (m.vertex y) := (m.endSheet_short ℓ hs h 1).trans (one_mul _)

theorem near_mem_nhds (x : X) : m.near (m.carrier x) ∈ nhds x :=
  (m.isOpen _ (m.carrier_mem x)).mem_nhds (Finset.Subset.refl _)

theorem endSheet_eq (g : Γ) : m.endSheet ℓ γ g = g * m.holonomy ℓ γ := by
  induction γ using short_path_induction m.near_mem_nhds generalizing g with
  | short z γ h => rw [m.endSheet_short ℓ (m.carrier_mem z) h, m.holonomy_short ℓ (m.carrier_mem z) h]
  | trans γ δ first second => rw [holonomy]; simp only [endSheet_trans, first, second, one_mul, mul_assoc]

theorem holonomy_trans : m.holonomy ℓ (γ.trans δ) = m.holonomy ℓ γ * m.holonomy ℓ δ :=
  (m.endSheet_trans ℓ γ δ 1).trans (m.endSheet_eq ℓ δ _)

theorem holonomy_map (f : Γ →* Q) : m.holonomy (ℓ.map f) γ = f (m.holonomy ℓ γ) := by
  induction γ using short_path_induction m.near_mem_nhds with
  | short z γ h => simp only [m.holonomy_short _ (m.carrier_mem z) h, Cocycle.map_label]
  | trans γ δ first second => simp only [holonomy_trans, first, second, map_mul]

/-- The holonomy of loops. It is inverted because Mathlib multiplies loops from right to left. -/
def holonomyHom (x : X) : FundamentalGroup X x →* Γ :=
  .mk' (fun γ => (m.holonomy ℓ γ.toPath)⁻¹) fun γ δ =>
    (congrArg _ (m.holonomy_trans ℓ δ.toPath γ.toPath)).trans (mul_inv_rev ..)

variable [PathConnectedSpace X]

theorem holonomy_link (hs : s ∈ K) (hx : x ∈ m.near s) (hy : y ∈ m.near s) :
    m.holonomy ℓ (m.link x y) = ℓ.label (m.vertex x) (m.vertex y) := by
  obtain ⟨γ, h⟩ := m.joinedIn hs hx hy
  rw [← m.mk_eq_link hs h, m.holonomy_short ℓ hs h]

variable {ℓ} {o : V} (h : ℓ.Presents o)

include h

/-- The label of the edge `u v` is the holonomy of the loop `o u v o`. -/
theorem holonomyHom_surjective : Function.Surjective (m.holonomyHom ℓ (m.point o)) := by
  have edge {u v} (spans : Spans K {u, v}) : m.holonomy ℓ (m.link (m.point u) (m.point v)) = ℓ.label u v := by
    obtain ⟨s, hs, sub⟩ := spans
    simpa using m.holonomy_link ℓ hs (m.point_mem (sub (.inl rfl))) (m.point_mem (sub (.inr rfl)))
  have back (v) : ℓ.label v o = 1 := by rw [← ℓ.inv_label (h.adjacent v), h.tree, inv_one]
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← h.generates, Subgroup.closure_le]
  rintro _ ⟨u, v, spans, rfl⟩
  refine (Subgroup.inv_mem_iff _).1
    ⟨.fromPath (((m.link _ (m.point u)).trans (m.link _ (m.point v))).trans (m.link _ _)), congrArg (·⁻¹) ?_⟩
  show m.holonomy ℓ (Path.Homotopic.Quotient.trans _ _) = _
  simp [holonomy_trans, edge spans, edge (h.adjacent u), edge (Set.pair_comm o v ▸ h.adjacent v), h.tree, back]

/-- Close up every path to a loop through `o`. The loops of the edges satisfy the relations of the group, and so define
a homomorphism that takes the holonomy of a path back to its loop. -/
theorem holonomyHom_injective : Function.Injective (m.holonomyHom ℓ (m.point o)) := by
  let route (x : X) := (m.link (m.point o) (m.point (m.vertex x))).trans (m.link _ x)
  have route_point (u : V) : route (m.point u) = m.link _ _ :=
    let ⟨s, hs, sub⟩ := h.adjacent u
    m.link_trans hs (m.point_mem (sub (by simp))) (m.point_mem (sub (by simp))) (m.point_mem (sub (by simp)))
  obtain ⟨loop, loop_trans, loop_eq_one⟩ := exists_loop route
  have triangle {s x y z} (hs : s ∈ K) (hx : x ∈ m.near s) (hy : y ∈ m.near s) (hz : z ∈ m.near s) :
      loop (m.link x y) * loop (m.link y z) = loop (m.link x z) := by rw [← loop_trans, m.link_trans hs hx hy hz]
  let edges : Cocycle K (FundamentalGroup X (m.point o))ᵐᵒᵖ :=
    ⟨fun u v => loop (m.link (m.point u) (m.point v)), fun ⟨s, hs, sub⟩ =>
      triangle hs (m.point_mem (sub (by simp))) (m.point_mem (sub (by simp))) (m.point_mem (sub (by simp)))⟩
  have spoke (x : X) : loop (m.link (m.point (m.vertex x)) x) = 1 := (loop_eq_one _).2 (by rw [route_point])
  obtain ⟨φ, hφ⟩ := h.universal _ edges fun v => (loop_eq_one _).2 <| by
    obtain ⟨s, hs, sub⟩ := h.adjacent v
    rw [route_point, route_point]
    exact m.link_trans hs (m.point_mem (sub (by simp))) (m.point_mem (sub (by simp))) (m.point_mem (sub (by simp)))
  have recover {x y : X} (γ : Path.Homotopic.Quotient x y) : φ (m.holonomy ℓ γ) = loop γ := by
    induction γ using short_path_induction m.near_mem_nhds with
    | @short x y z γ short =>
      have hs := m.carrier_mem z
      have hx : x ∈ m.near (m.carrier z) := γ.source ▸ short 0
      have hy : y ∈ m.near (m.carrier z) := γ.target ▸ short 1
      have hu := hx (m.vertex_mem x)
      have hv := hy (m.vertex_mem y)
      rw [m.holonomy_short ℓ hs short, hφ _ _ ⟨_, hs, Set.pair_subset hu hv⟩, m.mk_eq_link hs short]
      simpa [spoke] using
        (triangle hs (m.point_mem hu) (m.point_mem hv) hy).trans (triangle hs (m.point_mem hu) hx hy).symm
    | trans γ δ first second => rw [holonomy_trans, map_mul, first, second, loop_trans]
  refine (injective_iff_map_eq_one _).2 fun (γ : Path.Homotopic.Quotient _ _) trivial => ?_
  have closed := (loop_eq_one γ).1 (by rw [← recover, inv_eq_one.1 trivial, map_one])
  show γ = .refl _
  simpa [← Path.Homotopic.Quotient.trans_assoc] using congrArg (route (m.point o)).symm.trans closed

end Holonomy

/-- **The fundamental group is the edge-path group,** and the cover that belongs to a normal subgroup is a model of the
covering complex. -/
theorem exists_covers {ℓ : Cocycle K Γ} {o : V} (m : Model K X) (h : ℓ.Presents o) :
    PathConnectedSpace X ∧ ∃ (x : X) (e : FundamentalGroup X x ≃* Γ), ∀ (N : Subgroup Γ) [N.Normal],
      ∃ E : Cover (N.comap e.toMonoidHom),
        E.sheets = N.index ∧ Nonempty (Model (ℓ.map (QuotientGroup.mk' N)).cover E.space) := by
  have connected := m.pathConnectedSpace h.adjacent
  let _ : TopologicalSpace Γ := ⊥
  have : DiscreteTopology Γ := ⟨rfl⟩
  let x := m.point o
  refine ⟨connected, x, .ofBijective _ ⟨m.holonomyHom_injective h, m.holonomyHom_surjective h⟩, fun N _ => ?_⟩
  have := QuotientGroup.discreteTopology (isOpen_discrete (N : Set Γ))
  let c := ℓ.map (QuotientGroup.mk' N)
  have cov := m.isCoveringMap c
  let base := m.fibre c x 1
  have ends {y} (γ : Path.Homotopic.Quotient x y) : cov.monodromy γ base = m.fibre c y (m.holonomy ℓ γ : Γ) :=
    (Equiv.symm_apply_eq _).1 (m.holonomy_map ℓ γ (QuotientGroup.mk' N))
  have joined (e : (m.bundle c).TotalSpace) : Joined base.1 e := by
    obtain ⟨y, g⟩ := e
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
    obtain ⟨γ, hγ⟩ := m.holonomyHom_surjective h (g / m.holonomy ℓ (m.link x y))⁻¹
    obtain ⟨path⟩ := cov.liftPathQuotient (γ.toPath.trans (m.link x y)) base
    rw [ends, holonomy_trans, inv_injective hγ, div_mul_cancel] at path
    exact ⟨path⟩
  refine ⟨⟨.of (m.bundle c).TotalSpace, ⟨⟨base.1⟩, fun e e' => (joined e).symm.trans (joined e')⟩, ⟨_, cov.continuous⟩,
    cov, base.1, base.2, ?_⟩, (Nat.card_congr (m.fibre c x)).symm, ⟨m.cover c⟩⟩
  refine Subgroup.ext fun γ => (mem_range_mapOfEq cov base γ).trans ?_
  rw [ends γ.toPath, (m.fibre c x).apply_eq_iff_eq, QuotientGroup.eq_one_iff]
  exact N.inv_mem_iff.symm

end Model

end Lueck
