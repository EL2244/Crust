import FourSphere.Homotopy.Spheres
import FourSphere.Tubes.Basic
import FourSphere.Groups.Basic

/-!
# Removing and restoring a submanifold

Removing a point or a framed circle from a 4-manifold does not change its fundamental group. Restoring a framed 2-sphere
kills its meridian, and nothing else. Each is van Kampen's theorem for the complement and a product neighbourhood.
-/
noncomputable section

namespace FourSphere

open Set Function Holonomy Metric

/-- A quotient by two sets of relators can be taken in two steps. -/
theorem IsQuotientBy.exists_factor {G G₁ H : Type} [Group G] [Group G₁] [Group H] {f : G →* H} {f₁ : G →* G₁}
    {s t u : Set G} (hf : IsQuotientBy f u) (h₁ : IsQuotientBy f₁ s) (union : u = s ∪ t) :
    ∃ f₂ : G₁ →* H, (∀ g, f₂ (f₁ g) = f g) ∧ IsQuotientBy f₂ (f₁ '' t) := by
  subst union
  obtain ⟨f₂, eq⟩ := h₁.exists_lift f fun _ h => hf.eq_one (.inl h)
  refine ⟨f₂, eq, hf.surjective.forall.2 fun g => ⟨_, eq g⟩, le_antisymm (h₁.surjective.forall.2 fun g one => ?_) ?_⟩
  · have le : f.ker ≤ (Subgroup.normalClosure (f₁ '' t)).comap f₁ := hf.ker ▸ Subgroup.normalClosure_le_normal
      fun g h => h.elim (fun h => by simp [h₁.eq_one h]) fun h => Subgroup.subset_normalClosure (mem_image_of_mem f₁ h)
    exact le ((eq g).symm.trans one)
  · exact Subgroup.normalClosure_le_normal (by rintro _ ⟨g, h, rfl⟩; exact (eq g).trans (hf.eq_one (.inr h)))

section
variable {E F G H : Type} [TopologicalSpace E] [TopologicalSpace F] [Group G] [Group H] {X A B W : Set E}

/-- In a product, one may move in the first factor and then in the second. -/
theorem Holonomy.hol_pair {Y : Set F} (m : Holonomy (X ×ˢ Y) G) {x y : X} {a b : Y} (p : Path x y) (q : Path a b) :
    m.hol (p.pair q) = m.hol (p.pair (.refl a)) * m.hol ((Path.refl y).pair q) := by
  rw [← m.hol_trans, ← m.hol_homotopic ((Path.Homotopic.trans_refl p).pair (.refl_trans q)), Path.pair,
    ← Path.trans_prod_eq_prod_trans]
  exact congrArg m.hol (Path.map_trans ..)

/-- **Filling in a family of circles.** Suppose that, as far as fundamental groups can tell, the overlap is a product
`C × S¹` and `B` is `C`. Then adding `B` to `A` kills the circle. -/
theorem IsSplitting.exists_quotient (s : IsSplitting X A B W) {T : F × R 2 → E} {π : E → F} {C : Set F}
    (hT : IsPiOneIso T (C ×ˢ {u | ‖u‖ = 1}) W) (hπ : IsPiOneIso π B C)
    (project : ∀ a ∈ C ×ˢ {u : R 2 | ‖u‖ = 1}, π (T a) = a.1) {c : F} (hc : c ∈ C) {m : Holonomy A G} (hm : m.IsMarking)
    {μ : G} (reads : m.Reads (fun t => T (c, circle t)) μ) {f : G →* H} (hf : IsQuotientBy f {μ}) :
    ∃ m' : Holonomy X H, m'.IsMarking ∧ m.Induces m' id f := by
  obtain ⟨K, _, u, hu, hb⟩ := hπ.exists_marking
  have base : (c, circle 0) ∈ C ×ˢ {u : R 2 | ‖u‖ = 1} := ⟨hc, norm_circle 0⟩
  have hw := hT.isMap.mapsTo base
  have along : IsMap (·, circle 0) C (C ×ˢ {u : R 2 | ‖u‖ = 1}) := .inl base.2
  let k := (m.restrict s.subset_left).comap hT.isMap
  let fibre := (Path.refl (⟨c, hc⟩ : C)).pair circlePath
  have readsB (q : Loop base) :
      (u.comap hπ.isMap).hol ((q.image hT.isMap).mono s.subset_right) = u.hol (q.image .fst) :=
    u.hol_congr fun t => project _ (q t).2
  obtain ⟨d, rfl⟩ : ∃ d, d * k.hol fibre * d⁻¹ = μ :=
    isConj_iff.1 (((induces_comap m (((IsMap.inclusion s.subset_left).comp hT.isMap).comp (.inr hc))).reads
      (reads_circle _)).isConj reads)
  have killed : f (k.hol fibre) = 1 := by simpa [mul_inv_eq_one] using hf.eq_one rfl
  obtain ⟨f₂, hf₂⟩ := hu.exists_hom ((k.map f).comap along) ⟨c, hc⟩
  refine (s.vanKampen hw hm hb f f₂ (fun p => ?_) (fun g => Subgroup.mem_sup_left (hf.surjective g))
    fun L _ g₁ g₂ agree => ?_).imp fun m' h =>
      ⟨h.1, .of_loops hm.isPathConnected ⟨_, s.subset_left hw⟩ (.inclusion s.left.subset) h.2.1⟩
  · obtain ⟨q, hq⟩ := hT.exists_lift ⟨_, base⟩ p
    obtain ⟨n, hn⟩ := (k.comap (.inr hc)).exists_zpow (q.image .snd)
    have split : k.hol q = k.hol ((q.image .fst).image along) * k.hol fibre ^ n :=
      (k.hol_pair (q.image .fst) (q.image .snd)).trans (congrArg _ hn)
    rw [← m.hol_homotopic (hq.mono _), ← hol_homotopic _ (hq.mono s.subset_right), readsB, ← hf₂]
    exact (congrArg f split).trans (by simp [killed])
  · have agree (q : Loop base) : g₁ (k.hol q) = g₂ (u.hol (q.image .fst)) :=
      (agree (q.image hT.isMap)).trans (congrArg g₂ (readsB q))
    have one : g₁ (k.hol fibre) = 1 := (agree fibre).trans ((u.map g₂).hol_refl ⟨c, hc⟩)
    obtain ⟨g, hg⟩ := hf.exists_lift g₁ (by simp [one])
    refine ⟨g, fun x => (hg x).symm, fun x => ?_⟩
    obtain ⟨p, rfl⟩ := hu.surjective ⟨c, hc⟩ ⟨c, hc⟩ x
    rw [← hf₂]
    exact ((hg _).trans (agree (p.image along))).symm

variable [T2Space E] {p q : ℕ} {T : R p × R q → E} {r : ℝ}

/-- The sphere at the centre of a tube. -/
def zeroSection : Set (R p × R q) := {x | ‖x‖ = 1} ×ˢ {0}

theorem isCompact_zeroSection : IsCompact (zeroSection : Set (R p × R q)) :=
  .prod (by simpa [sphere] using isCompact_sphere (0 : R p) 1) isCompact_singleton

/-- A tube without the sphere at its centre. -/
def puncturedTube (r : ℝ) : Set (R p × R q) := {x | ‖x‖ = 1} ×ˢ {y | 0 < ‖y‖ ∧ ‖y‖ < r}

theorem puncturedTube_subset : (puncturedTube r : Set (R p × R q)) ⊆ tube r := fun _ h => ⟨h.1, h.2.2⟩

theorem isPiOneIso_fst_tube (two : 2 ≤ p) (pos : 0 < r) :
    IsPiOneIso Prod.fst (tube r : Set (R p × R q)) {x | ‖x‖ = 1} := by
  rw [show (tube r : Set (R p × R q)) = {x | ‖x‖ = 1} ×ˢ ball 0 r by ext; simp [tube]]
  exact .fst (isPathConnected_unitSphere two) ((convex_ball _ _).isSimplyConnected ⟨0, mem_ball_self pos⟩)

/-- A space is the union of a tube and the complement of its core. -/
theorem IsOpenEmb.isSplitting_tube (h : IsOpenEmb T (tube r) X) (pos : 0 < r) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    IsSplitting X (X \ T '' zeroSection) (T '' tube r) (T '' puncturedTube r) := by
  have sub : (zeroSection : Set (R p × R q)) ⊆ tube r := fun a ha => ⟨ha.1, by rwa [show a.2 = 0 from ha.2, norm_zero]⟩
  refine ⟨.diff (isCompact_zeroSection.image_of_continuousOn (h.continuousOn.mono sub)).isClosed, h.isOpenIn_image,
    fun x hx => or_iff_not_imp_right.2 fun no => ⟨hx, fun h => no (image_mono sub h)⟩, fun x => ⟨?_, ?_⟩,
    (h.isPiOneIso puncturedTube_subset ((isPathConnected_unitSphere hp).prod
      (isShell_between le_rfl (half_pos pos)
        (half_lt_self pos)).isPiOneIso.isPathConnected_target)).isPathConnected_target⟩
  · rintro ⟨a, ha, rfl⟩
    have mem := puncturedTube_subset ha
    exact ⟨⟨h.mapsTo mem, fun zero => norm_pos_iff.1 ha.2.1 ((h.mem_image_iff sub mem).1 zero).2⟩, a, mem, rfl⟩
  · rintro ⟨hx, a, ha, rfl⟩
    exact ⟨a, ⟨ha.1, norm_pos_iff.2 fun zero => hx.2 ⟨a, ⟨ha.1, zero⟩, rfl⟩, ha.2⟩, rfl⟩

/-- Removing a framed sphere of codimension at least 3. -/
theorem IsOpenEmb.isPiOneIso_diff (h : IsOpenEmb T (tube r) X) (pos : 0 < r) (hp : 2 ≤ p) (hq : 3 ≤ q)
    (connected : IsPathConnected (X \ T '' zeroSection) ∨ IsPathConnected X) :
      IsPiOneIso id (X \ T '' zeroSection) X := by
  have model : IsPiOneIso id (puncturedTube r : Set (R p × R q)) (tube r) :=
    (isPiOneIso_fst_tube hp pos).of_comp_left (.inclusion puncturedTube_subset)
      (.fst (isPathConnected_unitSphere hp) (isShell_between le_rfl (half_pos pos)
        (half_lt_self pos)).isSimplyConnected)
  exact (h.isSplitting_tube pos hp (by omega)).isPiOneIso
    ((h.isPiOneIso puncturedTube_subset model.isPathConnected_source).of_comp_right
      (.inclusion (image_mono puncturedTube_subset))
        ((h.isPiOneIso Subset.rfl model.isPathConnected_target).comp model))
    connected

/-- Restoring a framed sphere of codimension 2. -/
theorem IsOpenEmb.exists_fill {S : R p × R 2 → E} (h : IsOpenEmb S (tube r) X) (hp : 2 ≤ p)
    {m : Holonomy (X \ S '' zeroSection) G} (hm : m.IsMarking) {x : R p} (hx : ‖x‖ = 1) {ε : ℝ} (pos : 0 < ε)
      (lt : ε < r)
    {μ : G} (reads : m.Reads (fun t => S (x, ε • circle t)) μ) {f : G →* H} (hf : IsQuotientBy f {μ}) :
    ∃ m' : Holonomy X H, m'.IsMarking ∧ m.Induces m' id f := by
  have left : ∀ a ∈ tube r, invFunOn S (tube r) (S a) = a := fun _ ha => h.injOn.leftInvOn_invFunOn ha
  have scale : IsPiOneIso (fun a : R p × R 2 => (a.1, ε • a.2)) _ (puncturedTube r) :=
    (IsPiOneIso.id (isPathConnected_unitSphere hp)).prodMap (isShell_between le_rfl pos lt).isPiOneIso
  have fst := isPiOneIso_fst_tube (q := 2) hp (pos.trans lt)
  exact (h.isSplitting_tube (pos.trans lt) hp le_rfl).exists_quotient
    ((h.isPiOneIso puncturedTube_subset scale.isPathConnected_target).comp scale)
    (fst.comp (.of_isOpenEmb (h.inverse left) (LeftInvOn.image_image left) (.inr fst.isPathConnected_source)))
    (fun a ha => (congrArg Prod.fst (left _ (puncturedTube_subset (scale.isMap.mapsTo ha))) :)) hx hm reads hf

omit [T2Space E] in
/-- Removing finitely many sets, one at a time. -/
theorem isPiOneIso_diff_biUnion {ι : Type} {C : ι → Set E} (I : Finset ι)
    (step : ∀ (J : Finset ι) (i), i ∉ J → let Y := X \ ⋃ j ∈ J, C j
      IsPathConnected (Y \ C i) ∨ IsPathConnected Y → IsPiOneIso id (Y \ C i) Y)
    (eq : A = X \ ⋃ i ∈ I, C i) (connected : IsPathConnected A ∨ IsPathConnected X) : IsPiOneIso id A X := by
  classical
  induction I using Finset.induction_on generalizing A with
  | empty =>
    obtain rfl : A = X := by simpa using eq
    exact .id (connected.elim id id)
  | insert i J hi ih =>
    obtain rfl : A = (X \ ⋃ j ∈ J, C j) \ C i := by rw [eq]; ext; simp; tauto
    have last := step J i hi (connected.imp id fun h => (ih rfl (.inr h)).isPathConnected_source)
    exact (ih rfl (.inl last.isPathConnected_target)).comp last

end

variable {ι E G H : Type} [NormedAddCommGroup E] [Group G] [Group H] {X : Set E}

/-- Removing a point from an open set of `ℝ⁴`. -/
theorem isPiOneIso_diff_singleton {Ω : Set (R 4)} (isOpen : IsOpen Ω) (x : R 4)
    (connected : IsPathConnected (Ω \ {x}) ∨ IsPathConnected Ω) : IsPiOneIso id (Ω \ {x}) Ω := by
  by_cases hx : x ∈ Ω
  · obtain ⟨r, pos, sub⟩ := Metric.isOpen_iff.1 isOpen x hx
    have shell := (isShell_between (V := R 4) le_rfl (half_pos pos) (half_lt_self pos)).isSimplyConnected
    have punctured : IsSimplyConnected {y : R 4 | 0 < ‖y - x‖ ∧ ‖y - x‖ < r} :=
      (IsPiOneIso.of_inverse (φ := (· - x)) (ψ := (· + x)) (.of_continuous (by fun_prop) fun _ h => by exact h)
        (.of_continuous (by fun_prop) fun _ h => by simpa using h) (by simp) (by simp)
        (.inr shell.isPathConnected)).isSimplyConnected_iff.2 shell
    have s : IsSplitting Ω (Ω \ {x}) (ball x r) _ :=
      ⟨.diff isClosed_singleton, .of_isOpen isOpen_ball sub,
        fun y hy => (em (y = x)).symm.imp (⟨hy, ·⟩) (by rintro rfl; exact mem_ball_self pos),
        fun y => by have := @sub y; simp only [mem_ball_iff_norm] at this ⊢; simp [sub_eq_zero]; tauto,
        punctured.isPathConnected⟩
    exact s.isPiOneIso (.of_isSimplyConnected (.inclusion s.subset_right) punctured
      ((convex_ball x r).isSimplyConnected ⟨x, mem_ball_self pos⟩)) connected
  · rw [sdiff_singleton_eq_self hx] at connected ⊢
    exact .id (connected.elim id id)

/-- **Removing finitely many points** from an open set of `ℝ⁴` does not change its group. -/
theorem Marking.exists_diff_finite {Ω s : Set (R 4)} (m : Marking Ω G) (isOpen : IsOpen Ω) (finite : s.Finite) :
    ∃ m' : Marking (Ω \ s) G, m'.toHolonomy = m.toHolonomy.restrict fun _ h => h.1 :=
  have iso : IsPiOneIso id (Ω \ s) Ω := isPiOneIso_diff_biUnion (C := fun x => {x}) finite.toFinset
    (fun J x _ => isPiOneIso_diff_singleton (isOpen.sdiff (J.isCompact_biUnion fun _ _ =>
      isCompact_singleton).isClosed) x)
    (by ext; simp) (.inr m.isPathConnected)
  ⟨(iso.isMarking_comap.2 m.isMarking).toMarking, rfl⟩

/-- One small circle around a framed sphere tells how all of them read. -/
theorem Holonomy.readsMeridian_of_reads {m : Holonomy X G} {S : R 3 × R 2 → E} {r ε : ℝ} {x : R 3} {g : G}
    (hS : IsMap S {a | a ∈ tube r ∧ a.2 ≠ 0} X) (hx : ‖x‖ = 1) (pos : 0 < ε) (lt : ε < r)
    (h : m.Reads (fun t => S (x, ε • circle t)) g) : m.ReadsMeridian S g := by
  refine ⟨r, pos.trans lt, fun x' hx' ε' pos' lt' => ?_⟩
  let p := (isPathConnected_unitSphere (n := 3) (by omega)).path ⟨x, hx⟩ ⟨x', hx'⟩
  let q := (convex_Ioo 0 r).path ⟨ε, pos, lt⟩ ⟨ε', pos', lt'⟩
  have family : IsMap (fun a : ℝ × R 2 => (p.curve a.1, q.curve a.1 • a.2)) (Icc 0 1 ×ˢ {u | ‖u‖ = 1})
      {a | a ∈ tube r ∧ a.2 ≠ 0} :=
    .of_continuous (by fun_prop) fun a ha =>
      have size := q.curve_mem a.1
      have norm : ‖q.curve a.1 • a.2‖ = q.curve a.1 := by rw [norm_smul_of_nonneg size.1.le, ha.2, mul_one]
      ⟨⟨p.curve_mem _, norm.trans_lt size.2⟩, norm_pos_iff.1 (size.1.trans_eq norm.symm)⟩
  simpa [Path.curve] using Reads.homotopy (m := m) (g := g) (hS.comp family) (by simpa [Path.curve])

variable [NormedSpace ℝ E] [Coords E] {p q : ℕ}

/-- A tube of a framed family is still a tube when some of the other cores are removed. -/
theorem FramedAt.isOpenEmb_diff {T : ι → R p × R q → E} {r : ℝ} (h : FramedAt X T r) {J : Finset ι} {i : ι}
    (hi : i ∉ J) :
    IsOpenEmb (T i) (tube r) (X \ ⋃ j ∈ J, T j '' zeroSection) :=
  (h.emb i).1.codRestrict (fun _ h => h.1) fun a ha => ⟨(h.emb i).mapsTo ha, fun mem => by
    obtain ⟨j, hj, b, hb, eq⟩ := mem_iUnion₂.1 mem
    exact hi (h.disjoint j i b ⟨hb.1, by simpa [show b.2 = 0 from hb.2] using h.pos⟩ a ha eq ▸ hj)⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [Coords E] in
theorem core_eq_biUnion [Fintype ι] (T : ι → R p × R q → E) : core T = ⋃ i ∈ Finset.univ, T i '' zeroSection := by
  ext; simp [core, zeroSection, and_assoc]

variable [Finite ι]

theorem IsFramed.isPiOneIso_diff {T : ι → R 2 × R 3 → E} (framed : IsFramed X T)
    (connected : IsPathConnected (X \ core T) ∨ IsPathConnected X) : IsPiOneIso id (X \ core T) X :=
  let ⟨_, h⟩ := framed
  let _ := Fintype.ofFinite ι
  isPiOneIso_diff_biUnion Finset.univ (fun _ _ hi => (h.isOpenEmb_diff hi).isPiOneIso_diff h.pos le_rfl le_rfl)
    (by rw [core_eq_biUnion]) connected

/-- **Removing circles** does not change the group. -/
theorem Marking.exists_diff_circles (m : Marking X G) {T : ι → R 2 × R 3 → E} (framed : IsFramed X T) :
    ∃ m' : Marking (X \ core T) G, ∀ γ g, m'.Reads γ g ↔ m.Reads γ g ∧ ∀ t, γ t ∉ core T :=
  ⟨((framed.isPiOneIso_diff (.inr m.isPathConnected)).isMarking_comap.2 m.isMarking).toMarking, fun _ _ =>
    (reads_restrict (m := m.toHolonomy) (A := X \ core T) fun _ h => h.1).trans
      (and_congr_right fun h => forall_congr' fun t => and_iff_right (h.mem t))⟩

/-- **Restoring circles** does not change the group. -/
theorem Marking.exists_fill_circles {T : ι → R 2 × R 3 → E} (m : Marking (X \ core T) G) (framed : IsFramed X T) :
    ∃ m' : Marking X G, ∀ γ g, m.Reads γ g → m'.Reads γ g :=
  let ⟨_, hm', induces⟩ := (framed.isPiOneIso_diff (.inl m.isPathConnected)).exists_push m.isMarking
  ⟨hm'.toMarking, fun _ _ => induces.reads⟩

/-- **Restoring 2-spheres** kills their meridians. -/
theorem Marking.exists_fill_spheres {S : ι → R 3 × R 2 → E} (m : Marking (X \ core S) G) (framed : IsFramed X S)
    {μ : ι → G} (reads : ∀ i, m.ReadsMeridian (S i) (μ i)) {f : G →* H} (hf : IsQuotientBy f (range μ)) :
    ∃ m' : Marking X H, ∀ γ g, m.Reads γ g → m'.Reads γ (f g) := by
  classical
  obtain ⟨r, h⟩ := framed
  let _ := Fintype.ofFinite ι
  suffices ∀ (I : Finset ι) (Y), Y = X \ ⋃ i ∈ I, S i '' zeroSection → ∀ (G : Type) [Group G] (m : Marking Y G)
    (μ : ι → G)
      (f : G →* H), (∀ i ∈ I, m.ReadsMeridian (S i) (μ i)) → IsQuotientBy f (μ '' I) →
      ∃ m' : Marking X H, ∀ γ g, m.Reads γ g → m'.Reads γ (f g) from
    this Finset.univ _ (by rw [core_eq_biUnion]) G m μ f (fun i _ => reads i) (by simpa using hf)
  clear reads hf m
  intro I
  induction I using Finset.induction_on with
  | empty =>
    intro Y eq G _ m μ f _ hf
    obtain rfl : Y = X := by simpa using eq
    obtain ⟨g, left⟩ := hf.exists_lift (.id G) (by simp)
    exact ⟨(m.isMarking.map ⟨LeftInverse.injective (g := g) left, hf.surjective⟩).toMarking, fun _ _ h => h.map f⟩
  | insert i J hi ih =>
    intro Y eq G _ m μ f reads hf
    obtain rfl : Y = (X \ ⋃ j ∈ J, S j '' zeroSection) \ S i '' zeroSection := by
      rw [eq]; ext; simp only [mem_sdiff, mem_iUnion₂, Finset.mem_insert]; grind
    obtain ⟨s, pos, small⟩ := reads i (by simp)
    obtain ⟨ε, hε, lt⟩ := exists_between (lt_min pos h.pos)
    obtain ⟨x, hx⟩ := (isPathConnected_unitSphere (n := 3) (by omega)).nonempty
    have first := IsQuotientBy.mk' {μ i}
    generalize QuotientGroup.mk' (Subgroup.normalClosure {μ i}) = f₁ at first
    obtain ⟨m₁, hm₁, induces⟩ := (h.isOpenEmb_diff hi).exists_fill (by omega) m.isMarking hx hε (lt_min_iff.1 lt).2
      (small x hx ε hε (lt_min_iff.1 lt).1) first
    obtain ⟨f₂, eq, second⟩ := hf.exists_factor (t := μ '' J) first (by simp [image_insert_eq])
    obtain ⟨m', hm'⟩ := ih _ rfl _ hm₁.toMarking (f₁ ∘ μ) f₂
      (fun j hj => (reads j (by simp [hj])).imp fun _ h => ⟨h.1, fun x hx ε pos lt =>
        induces.reads (h.2 x hx ε pos lt)⟩)
      (image_comp f₁ μ J ▸ second)
    exact ⟨m', fun γ g h => eq g ▸ hm' _ _ (induces.reads h)⟩

end FourSphere
