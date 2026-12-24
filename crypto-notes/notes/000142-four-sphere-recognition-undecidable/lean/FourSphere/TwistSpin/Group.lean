import FourSphere.TwistSpin.Spinning

/-!
# The group of a twist-spun knot

Over the cylinder, the complement of the twist spin is a circle times the complement of the long knot, so its group is
`ℤ × G`. Each cap fills in a circle. Because of the `n` twists, that circle also winds `n` times around the knot, and so
it represents `(1, μⁿ)`.
-/
noncomputable section

namespace FourSphere.TwistSpin

open Set Metric Holonomy Multiplicative

variable {G H : Type} [Group G] [Group H] {τ : R 2 × R 2 → R 2 × R 2} {j : ℝ × R 2 → ℝ × R 2} {σ : ℝ}

/-- The upper (`σ = 1`) or lower (`σ = -1`) cap of the sphere, with a rim of the cylinder, is contractible. -/
theorem isSimplyConnected_cap (hσ : σ = 1 ∨ σ = -1) : IsSimplyConnected {x : R 3 | ‖x‖ = 1 ∧ 3 / 5 < σ * x 2} := by
  have corner : (fun _ => σ) ∈ {x : R 3 | ‖x‖ = 1 ∧ 3 / 5 < σ * x 2} := by
    have : |σ| = 1 := by grind
    exact ⟨(norm_eq_iff one_pos).2 ⟨fun _ => this.le, 0, this.ge⟩, by obtain rfl | rfl := hσ <;> norm_num⟩
  have convex : Convex ℝ {x : R 3 | 3 / 5 < σ * x 2} := convex_halfSpace_gt (σ • .proj 2 : R 3 →ₗ[ℝ] ℝ).isLinear _
  have line : IsMap (fun a : ℝ × R 3 => (fun _ => σ) + a.1 • (a.2 - fun _ => σ))
      (Icc 0 1 ×ˢ {x : R 3 | ‖x‖ = 1 ∧ 3 / 5 < σ * x 2}) (closedBall 0 1 ∩ {x | 3 / 5 < σ * x 2}) :=
    .of_continuous (by fun_prop) fun a ha => ((convex_closedBall 0 1).inter convex).add_smul_sub_mem
      ⟨mem_closedBall_zero_iff.2 corner.1.le, corner.2⟩ ⟨mem_closedBall_zero_iff.2 ha.2.1.le, ha.2.2⟩ ha.1
  have ne {x : R 3} (h : 3 / 5 < σ * x 2) : x ≠ 0 := by rintro rfl; norm_num at h
  suffices project : IsMap (fun x : R 3 => ‖x‖⁻¹ • x) (closedBall 0 1 ∩ {x | 3 / 5 < σ * x 2})
      {x | ‖x‖ = 1 ∧ 3 / 5 < σ * x 2} from
    .of_contraction corner ((project.comp line).mapsHomotopic fun x hx => by simp [-pi_norm_const, corner.1, hx.1])
  refine isMap_normalize.restrict (fun _ h => ne h.2) fun x hx => ⟨isMap_normalize.mapsTo (ne hx.2), ?_⟩
  show 3 / 5 < σ * (‖x‖⁻¹ * x 2)
  rw [mul_left_comm, lt_inv_mul_iff₀ (norm_pos_iff.2 (ne hx.2))]
  linarith [mem_closedBall_zero_iff.1 hx.1, show 3 / 5 < σ * x 2 from hx.2]

/-- The part of the complement of the twist spin that lies over the heights in `I`. -/
def exterior (τ : R 2 × R 2 → R 2 × R 2) (j : ℝ × R 2 → ℝ × R 2) (I : Set ℝ) : Set (R 3 × R 2) :=
  {a | a.1 2 ∈ I} ∩ (tube 1 \ spin τ j '' zeroSection)

private def puncturedDisc : Set (R 2) := {y | 0 < ‖y‖ ∧ ‖y‖ < 1}

private theorem isShell_puncturedDisc : IsShell puncturedDisc (1 / 2) :=
  isShell_between le_rfl (by norm_num) (by norm_num)

private theorem smul_circle_mem {ε : ℝ} (pos : 0 < ε) (lt : ε < 1) (t : ℝ) : ε • circle t ∈ puncturedDisc := by
  rw [puncturedDisc, mem_ofPred_eq, norm_smul_of_nonneg pos.le, norm_circle, mul_one]
  exact ⟨pos, lt⟩

variable (hτ : IsTwist τ) (hj : IsLongKnot j)
include hj

/-- A loop in a disc across one end of a long knot reads as a power of the meridian, given by its winding number. -/
private theorem reads_end {m : Holonomy (arcComplement j) G} {z : ℝ} (far : 3 / 5 < |z|) (lt : |z| < 1) {μ : G}
    (meridian : m.Reads (fun t => (z, (1 / 2 : ℝ) • circle t)) μ) {γ : ℝ → R 2} (mem : ∀ t, γ t ∈ puncturedDisc) {n : ℕ}
    (winds : winding.Reads γ (ofAdd 1 ^ n)) : m.Reads (fun t => (z, γ t)) (μ ^ n) := by
  have sub : puncturedDisc ⊆ {y | y ≠ 0} := fun _ h => norm_pos_iff.1 h.1
  have disc : (winding.restrict sub).IsMarking :=
    (isShell_puncturedDisc.isPiOneIso_of_subset (isShell_ne_zero (by norm_num)) sub).isMarking_comap.2 winding.isMarking
  obtain ⟨φ, hφ⟩ := disc.exists_induces m (φ := (z, ·))
    (.of_continuous (by fun_prop) fun y hy => (hj.mem_arcComplement far).2 ⟨⟨lt, hy.2⟩, sub hy⟩)
  have one := (hφ.reads ((reads_restrict sub).2
    ⟨reads_winding (r := 1 / 2) (by norm_num), smul_circle_mem (by norm_num) (by norm_num)⟩)).isConj meridian
  exact (hφ.reads ((reads_restrict sub).2 ⟨winds, mem⟩)).conj (map_pow φ _ n ▸ one.pow n)

include hτ

private theorem exterior_of_far {I : Set ℝ} (far : ∀ z ∈ I, 3 / 5 < |z|) :
    exterior τ j I = {x | ‖x‖ = 1 ∧ x 2 ∈ I} ×ˢ puncturedDisc := Set.ext fun _ =>
  ⟨fun ⟨hI, ha, no⟩ => ⟨⟨ha.1, hI⟩, norm_pos_iff.2 ((hτ.notMem_spin_iff_of_far hj ha (far _ hI)).1 no), ha.2⟩,
    fun ⟨⟨hx, hI⟩, pos, lt⟩ => ⟨hI, ⟨hx, lt⟩, (hτ.notMem_spin_iff_of_far hj ⟨hx, lt⟩ (far _ hI)).2
      (norm_pos_iff.1 pos)⟩⟩

/-- Over the cylinder, the group is `ℤ × G`. -/
theorem exists_marking_cylinder (m : Marking (arcComplement j) G) :
    ∃ m' : Marking (exterior τ j {z | |z| < 1}) (Multiplicative ℤ × G), ∀ z, |z| < 1 → ∀ g,
      (∀ y, ‖y‖ < 1 → m.Reads (fun t => (z, (τ (circle t, y)).2)) g →
        m'.Reads (fun t => (above (circle t) z, y)) (ofAdd 1, g)) ∧
      ∀ γ : ℝ → R 2, m.Reads (fun t => (z, γ t)) g → m'.Reads (fun t => (above (circle 0) z, γ t)) (1, g) := by
  obtain ⟨w, one⟩ := exists_marking_circle
  obtain ⟨f, g, left, right⟩ := hτ.homeomorphism
  have sub : {u : R 2 | ‖u‖ = 1} ×ˢ arcComplement j ⊆ ring := fun _ h => ⟨h.1, h.2.1⟩
  have sub' : exterior τ j {z | |z| < 1} ⊆ sleeve := fun _ h => ⟨h.1, h.2.1⟩
  have product := w.isMarking.prod m.isMarking
  obtain ⟨m', hm', induces⟩ := (IsPiOneIso.of_inverse (Y := exterior τ j {z | |z| < 1})
    (g.restrict sub fun b hb => have mem := g.mapsTo (sub hb)
      ⟨mem.1, mem.2, (hτ.notMem_spin_iff hj mem).2 ((right b (sub hb)).symm ▸ hb.2)⟩)
    (f.restrict sub' fun a ha => ⟨(f.mapsTo (sub' ha)).1, (hτ.notMem_spin_iff hj (sub' ha)).1 ha.2.2⟩)
    (fun b hb => right b (sub hb)) (fun a ha => left a (sub' ha)) (.inl product.isPathConnected)).exists_push product
  have back {z y} (t) (hz : |z| < 1) (hy : ‖y‖ < 1) :
      toSleeve τ (circle t, z, (τ (circle t, y)).2) = (above (circle t) z, y) := by
    simpa [toRing] using left (above (circle t) z, y) ⟨hz, norm_above (norm_circle t) hz, hy⟩
  refine ⟨hm'.toMarking, fun z hz g => ⟨fun y hy h => ?_, fun γ h => ?_⟩⟩
  · exact (induces.reads ((one ▸ w.reads_circle).prod h)).congr fun t => back t hz hy
  · refine (induces.reads ((w.reads_const (norm_circle 0)).prod h)).congr fun t => ?_
    have hy : ‖γ t‖ < 1 := (max_lt_iff.1 (h.mem t).1).2
    simpa [hτ.start _ hy.le] using back 0 hz hy

/-- Adding a cap kills the circle along its rim. -/
theorem exists_marking_cap (hσ : σ = 1 ∨ σ = -1) {I I' : Set ℝ} (isOpen : IsOpen I)
    (union : ∀ z, z ∈ I' ↔ z ∈ I ∨ 3 / 5 < σ * z) (rim : ∀ z, 3 / 5 < σ * z → (z ∈ I ↔ σ * z < 1))
    (m : Marking (exterior τ j I) G) {ν : G}
    (reads : m.Reads (fun t => (above (circle t) (σ * (4 / 5)), (1 / 2 : ℝ) • circle 0)) ν) {f : G →* H}
    (hf : IsQuotientBy f {ν}) :
    ∃ m' : Marking (exterior τ j I') H, ∀ γ g, m.Reads γ g → m'.Reads γ (f g) := by
  obtain rfl : I' = I ∪ {z | 3 / 5 < σ * z} := Set.ext union
  let J : Set ℝ := {z | σ * z ∈ Ioo (3 / 5) 1}
  have height {z : ℝ} (h : 3 / 5 < σ * z) : |z| = σ * z := by clear * - hσ h; grind
  have band {z} (h : z ∈ J) : 3 / 5 < |z| ∧ |z| < 1 := (height h.1).symm ▸ h
  have level : σ * (4 / 5) ∈ J := by obtain rfl | rfl := hσ <;> norm_num [J]
  have interval : IsSimplyConnected J := ((convex_Ioo _ _).smul_preimage σ).isSimplyConnected ⟨_, level⟩
  have cylinder : IsPiOneIso (fun a => above a.1 a.2) ({u | ‖u‖ = 1} ×ˢ J) {x | ‖x‖ = 1 ∧ x 2 ∈ J} :=
    .of_inverse (ψ := fun x => (shadow x, x 2)) (.of_continuous (by fun_prop) fun a h =>
      ⟨norm_above h.1 (band h.2).2, h.2⟩)
      (.of_continuous (by fun_prop) fun x h => ⟨(norm_shadow (band h.2).2).2 h.1, h.2⟩) (by simp) (by simp)
      (.inl (isPathConnected_circle.prod interval.isPathConnected))
  have disc := isShell_puncturedDisc.isPiOneIso.isPathConnected_target
  have overlap : IsPiOneIso (fun a : R 2 × R 2 => (above a.2 (σ * (4 / 5)), a.1)) (puncturedDisc ×ˢ {u | ‖u‖ = 1})
      (exterior τ j J) := by
    rw [exterior_of_far hτ hj fun _ h => (band h).1]
    exact ((cylinder.comp (.inl isPathConnected_circle interval level)).prodMap (.id disc)).comp
      (.swap disc isPathConnected_circle)
  have cap : IsPiOneIso Prod.snd (exterior τ j {z | 3 / 5 < σ * z}) puncturedDisc := by
    rw [exterior_of_far hτ hj (I := {z | 3 / 5 < σ * z}) fun _ h => (height h).symm ▸ h]
    exact .snd (isSimplyConnected_cap hσ) disc
  have part {A B : Set ℝ} (isOpen : IsOpen A) (sub : A ⊆ B) : IsOpenIn (exterior τ j A) (exterior τ j B) :=
    ⟨{a | a.1 2 ∈ A}, isOpen.preimage (f := fun a : R 3 × R 2 => a.1 2) (by fun_prop),
      Set.ext fun _ => ⟨fun h => ⟨h.1, sub h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩⟩
  have s : IsSplitting (exterior τ j (I ∪ {z | 3 / 5 < σ * z})) (exterior τ j I) (exterior τ j {z | 3 / 5 < σ * z})
      (exterior τ j J) :=
    ⟨part isOpen subset_union_left, part (isOpen_lt continuous_const (by fun_prop)) subset_union_right,
      fun a h => h.1.imp (⟨·, h.2⟩) (⟨·, h.2⟩), fun a => ⟨fun h => ⟨⟨(rim _ h.1.1).2 h.1.2, h.2⟩, h.1.1, h.2⟩,
        fun h => ⟨⟨h.2.1, (rim _ h.2.1).1 h.1.1⟩, h.1.2⟩⟩, overlap.isPathConnected_target⟩
  obtain ⟨m', hm', induces⟩ := s.exists_quotient overlap cap (fun _ _ => rfl)
    (smul_circle_mem (ε := 1 / 2) (by norm_num) (by norm_num) 0) m.isMarking reads hf
  exact ⟨hm'.toMarking, fun _ _ => induces.reads⟩

/-- Adding both caps, when their rims represent the same class. -/
theorem exists_marking_caps (m : Marking (exterior τ j {z | |z| < 1}) G) {ν : G}
    (rim : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → m.Reads (fun t => (above (circle t) (σ * (4 / 5)), (1 / 2 : ℝ) • circle 0)) ν)
    {f : G →* H} (hf : IsQuotientBy f {ν}) :
    ∃ m' : Marking (tube 1 \ spin τ j '' zeroSection) H, ∀ γ g, m.Reads γ g → m'.Reads γ (f g) := by
  obtain ⟨m₁, reads₁⟩ := exists_marking_cap hτ hj (.inl rfl) (I := {z | |z| < 1}) (I' := Ioi (-1))
    (isOpen_lt continuous_abs continuous_const) (by simp only [mem_Ioi, mem_ofPred_eq, abs_lt]; clear * -; grind)
    (by simp only [mem_ofPred_eq, abs_lt]; clear * -; grind) m (rim 1 (.inl rfl)) hf
  rw [← show exterior τ j univ = tube 1 \ spin τ j '' zeroSection from univ_inter _]
  obtain ⟨m₂, reads₂⟩ := exists_marking_cap hτ hj (.inr rfl) (I := Ioi (-1)) (I' := univ) isOpen_Ioi
    (by simp only [mem_Ioi, mem_univ]; clear * -; grind) (by simp only [mem_Ioi]; clear * -; grind)
    m₁ (reads₁ _ _ (rim (-1) (.inr rfl))) (f := .id H)
    ⟨Function.surjective_id, le_antisymm (by simp) (Subgroup.normalClosure_le_normal (by simp [hf.eq_one rfl]))⟩
  exact ⟨m₂, fun γ g h => reads₂ _ _ (reads₁ γ g h)⟩

omit hτ in
/-- **Zeeman's theorem on the group of the `n`-twist spin** of a knot with group `G` and meridian `μ`. -/
theorem IsLongKnot.isKnotGroup (m : Marking (arcComplement j) G) {μ : G}
    (meridian : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → m.Reads (fun t => (σ * (4 / 5), (1 / 2 : ℝ) • circle t)) μ) {n : ℕ}
    {f : Multiplicative ℤ × G →* H} (hf : IsQuotientBy f {(ofAdd 1, μ ^ n)}) : IsKnotGroup H (f (1, μ)) := by
  obtain ⟨τ, hτ, winds⟩ := exists_twist n
  have level {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : 3 / 5 < |σ * (4 / 5)| ∧ |σ * (4 / 5)| < 1 := by
    obtain rfl | rfl := hσ <;> norm_num [abs_eq_max_neg]
  -- the cylinder, and then the two caps
  obtain ⟨m₁, reads₁⟩ := exists_marking_cylinder hτ hj m
  have rim (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
      m₁.Reads (fun t => (above (circle t) (σ * (4 / 5)), (1 / 2 : ℝ) • circle 0)) (ofAdd 1, μ ^ n) := by
    have mem := smul_circle_mem (ε := 1 / 2) (by norm_num) (by norm_num) 0
    refine (reads₁ _ (level hσ).2 _).1 _ mem.2
      (reads_end hj (level hσ).1 (level hσ).2 (meridian σ hσ) (fun t => ?_) (winds _ mem.1 mem.2.le))
    rwa [puncturedDisc, mem_ofPred_eq, hτ.norm (circle t, (1 / 2 : ℝ) • circle 0) ⟨norm_circle t, mem.2.le⟩]
  obtain ⟨m₂, reads₂⟩ := exists_marking_caps hτ hj m₁ rim hf
  -- the rest of `ℝ⁴`
  obtain ⟨r, pos, emb⟩ := hτ.exists_isPLEmb_spin hj
  have inTube : IsFramed (tube 1) fun _ : Unit => spin τ j := ⟨r, pos, fun _ => emb, fun _ _ _ _ _ _ _ => rfl⟩
  have core_eq : core (fun _ : Unit => spin τ j) = spin τ j '' zeroSection := by ext; simp [core_eq_biUnion]
  have iso := isPiOneIso_unknot (core_eq ▸ inTube.isCompact_core) (core_eq ▸ inTube.core_subset) m₂.isPathConnected
  rw [show unknot '' (spin τ j '' zeroSection) = core fun _ : Unit => unknot ∘ spin τ j by
    rw [core_comp, core_eq]] at iso
  obtain ⟨m₃, hm₃, induces⟩ := iso.exists_push m₂.isMarking
  refine ⟨_, inTube.map isPLEmb_unknot, hm₃.toMarking, fun _ => ?_⟩
  -- a small meridian near the upper cap
  obtain ⟨far, lt⟩ := level (.inl rfl)
  have hx := norm_above (norm_circle 0) lt
  obtain ⟨δ, hδ, fixed⟩ := Metric.eventually_nhds_iff.1 (hτ.spin_ends hj (x := above (circle 0) (1 * (4 / 5))) far)
  obtain ⟨ε, hε, small⟩ := exists_between (lt_min (lt_min pos hδ) one_pos)
  simp only [lt_min_iff] at small
  have mem := smul_circle_mem hε small.2
  have around := reads_end hj far lt (meridian 1 (.inl rfl)) mem (n := 1) (by simpa using reads_winding hε)
  rw [pow_one] at around
  have whole := (isPLEmb_unknot.comp emb).1
  refine readsMeridian_of_reads (whole.isMap.restrict (fun _ h => h.1) fun a ha ⟨_, x, hx, eq⟩ =>
    ha.2 (congrArg Prod.snd (whole.injOn (mem_tube_zero hx pos) ha.1 eq).symm)) hx hε small.1.1
    ((induces.reads (reads₂ _ _ ((reads₁ _ lt μ).2 _ around))).congr fun t =>
      congrArg unknot (fixed ?_ ⟨hx, (mem t).2⟩))
  simpa [dist_eq_norm, norm_smul_of_nonneg hε.le, hδ] using small.1.2

end FourSphere.TwistSpin
