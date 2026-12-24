import FourSphere.TwistSpin.Rotation
import FourSphere.TwistSpin.Unknot
import FourSphere.TwistSpin.LocalEmbedding

/-!
# Twist spinning

The unit sphere of `R 3` is a cylinder with two caps, and over the cylinder its tube is a circle times a 3-ball. We
identify the two with a twist, and tie the same knot in the axis of each ball. This is Zeeman's construction.
-/
noncomputable section

namespace FourSphere.TwistSpin

open Set Metric Filter Topology

/-- A knot tied in the middle part of the axis of `ℝ × R 2`, with a product neighbourhood. -/
structure IsLongKnot (j : ℝ × R 2 → ℝ × R 2) : Prop where
  isSemilinear : IsSemilinearMap j
  isLocalEmb : ∀ z, IsLocalEmbAt j univ univ (z, 0)
  ends : ∀ z, 3 / 5 < |z| → ∀ᶠ w in 𝓝 (z, 0), j w = w
  middle : ∀ z, |z| ≤ 3 / 5 → ‖j (z, 0)‖ ≤ 3 / 5
  injOn : InjOn (fun z => j (z, 0)) {z | |z| ≤ 3 / 5}

/-- The complement of a long knot in the unit ball. -/
def arcComplement (j : ℝ × R 2 → ℝ × R 2) : Set (ℝ × R 2) := {w | ‖w‖ < 1 ∧ ∀ z, j (z, 0) ≠ w}

namespace IsLongKnot

variable {j : ℝ × R 2 → ℝ × R 2} (hj : IsLongKnot j) {z : ℝ}
include hj

theorem straight (h : 3 / 5 < |z|) : j (z, 0) = (z, 0) := (hj.ends z h).self_of_nhds

theorem straight_of_far (h : 3 / 5 < ‖j (z, 0)‖) : j (z, 0) = (z, 0) :=
  hj.straight (not_le.1 fun le => not_le.2 h (hj.middle z le))

theorem injective {z' : ℝ} (eq : j (z, 0) = j (z', 0)) : z = z' := by
  rcases lt_or_ge (3 / 5) ‖j (z, 0)‖ with far | near
  · exact congrArg Prod.fst ((hj.straight_of_far far).symm.trans (eq.trans (hj.straight_of_far (eq ▸ far))))
  · have middle {z} (near : ‖j (z, 0)‖ ≤ 3 / 5) : |z| ≤ 3 / 5 :=
      not_lt.1 fun h => not_le.2 h ((le_max_left _ _).trans (hj.straight h ▸ near))
    exact hj.injOn (middle near) (middle (eq ▸ near)) eq

theorem norm_lt_iff : ‖j (z, 0)‖ < 1 ↔ |z| < 1 := by
  rcases lt_or_ge (3 / 5) |z| with h | h
  · simp [hj.straight h]
  · exact iff_of_true (by linarith [hj.middle z h]) (by linarith)

theorem mem_arcComplement {y : R 2} (far : 3 / 5 < |z|) : (z, y) ∈ arcComplement j ↔ (|z| < 1 ∧ ‖y‖ < 1) ∧ y ≠ 0 := by
  refine and_congr max_lt_iff ⟨fun h zero => h z (zero ▸ hj.straight far), fun ne z' eq => ne ?_⟩
  exact congrArg Prod.snd (eq.symm.trans (hj.straight_of_far (eq ▸ far.trans_le (le_max_left _ _))))

end IsLongKnot

/-- The part of the tube of the 2-sphere that lies over the open cylinder. -/
def sleeve : Set (R 3 × R 2) := {a | |a.1 2| < 1} ∩ tube 1

/-- A circle times the unit 3-ball. -/
def ring : Set (R 2 × ℝ × R 2) := {u | ‖u‖ = 1} ×ˢ {w | ‖w‖ < 1}

theorem isOpenIn_sleeve : IsOpenIn sleeve (tube 1) := ⟨_, isOpen_lt (by fun_prop) continuous_const, rfl⟩

/-- The projection of `R 3` to the plane. -/
def shadow (x : R 3) : R 2 := fun i => x i.castSucc

/-- The point at height `z` above a point of the plane. -/
def above (u : R 2) (z : ℝ) : R 3 := ![u 0, u 1, z]

@[simp] theorem shadow_above (u : R 2) (z : ℝ) : shadow (above u z) = u := by funext i; fin_cases i <;> rfl

@[simp] theorem above_two (u : R 2) (z : ℝ) : above u z 2 = z := rfl

@[simp] theorem above_shadow (x : R 3) : above (shadow x) (x 2) = x := by funext i; fin_cases i <;> rfl

@[fun_prop] theorem continuous_shadow : Continuous shadow := continuous_pi fun _ => continuous_apply _

@[fun_prop] theorem continuous_above : Continuous fun a : R 2 × ℝ => above a.1 a.2 := by unfold above; fun_prop

theorem norm_shadow {x : R 3} (h : |x 2| < 1) : ‖shadow x‖ = 1 ↔ ‖x‖ = 1 := by
  have : ‖x‖ = max ‖shadow x‖ |x 2| :=
    le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
        Fin.lastCases (le_max_right _ _) (fun i => le_max_of_le_left (norm_le_pi_norm (shadow x) i)) i)
      (max_le ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun _ => norm_le_pi_norm x _) (norm_le_pi_norm x 2))
  grind

theorem norm_above {u : R 2} {z : ℝ} (hu : ‖u‖ = 1) (hz : |z| < 1) : ‖above u z‖ = 1 :=
  (norm_shadow (x := above u z) hz).1 (by simpa)

variable (τ : R 2 × R 2 → R 2 × R 2) (j : ℝ × R 2 → ℝ × R 2)

/-- The identification of the sleeve with the ring, twisted by `τ`. -/
def toRing (a : R 3 × R 2) : R 2 × ℝ × R 2 := (shadow a.1, a.1 2, (τ (shadow a.1, a.2)).2)

def toSleeve (b : R 2 × ℝ × R 2) : R 3 × R 2 := (above b.1 b.2.1, (inverseOn τ solidTorus (b.1, b.2.2)).2)

/-- **The twist spin** of the long knot `j`, inside the tube of the 2-sphere. -/
def spin (a : R 3 × R 2) : R 3 × R 2 := if |a.1 2| < 1 then toSleeve τ ((toRing τ a).1, j (toRing τ a).2) else a

variable {τ j} {a : R 3 × R 2} {x : R 3}

namespace IsTwist

variable (hτ : IsTwist τ)
include hτ

theorem norm_toRing (ha : a ∈ sleeve) : ‖(toRing τ a).2.2‖ = ‖a.2‖ := hτ.norm _ ⟨(norm_shadow ha.1).2 ha.2.1, ha.2.2.le⟩

/-- The sleeve and the ring are homeomorphic. -/
theorem homeomorphism : IsMap (toRing τ) sleeve ring ∧ IsMap (toSleeve τ) ring sleeve ∧
    (∀ a ∈ sleeve, toSleeve τ (toRing τ a) = a) ∧ ∀ b ∈ ring, toRing τ (toSleeve τ b) = b := by
  have left (c) (hc : c ∈ solidTorus) := inverseOn_apply hτ.equiv.injOn hc
  have inverse : IsMap (inverseOn τ solidTorus) solidTorus solidTorus := by
    simpa only [hτ.equiv.image_eq] using (hτ.equiv.1.1.inverse left).isMap
  have right (c) (hc : c ∈ solidTorus) :
      τ (c.1, (inverseOn τ solidTorus c).2) = c ∧ ‖(inverseOn τ solidTorus c).2‖ = ‖c.2‖ := by
    obtain ⟨d, hd, rfl⟩ := hτ.equiv.image_eq.ge hc
    rw [left d hd, hτ.fst d hd, hτ.norm d hd]
    exact ⟨rfl, rfl⟩
  have down : IsMap (fun a => (shadow a.1, a.2)) sleeve solidTorus :=
    .of_continuous (by fun_prop) fun a ha => ⟨(norm_shadow ha.1).2 ha.2.1, ha.2.2.le⟩
  have down' : IsMap (fun b => (b.1, b.2.2)) ring solidTorus :=
    .of_continuous (by fun_prop) fun b hb => ⟨hb.1, (max_lt_iff.1 hb.2).2.le⟩
  refine ⟨⟨?_, fun a ha => ⟨(down.mapsTo ha).1, max_lt ha.1 ((hτ.norm_toRing ha).trans_lt ha.2.2)⟩⟩,
    ⟨?_, fun b hb => ?_⟩,
    fun a ha => ?_, fun b hb => ?_⟩
  · exact (Continuous.continuousOn (by fun_prop)).prodMk <| (Continuous.continuousOn (by fun_prop)).prodMk <|
      continuous_snd.comp_continuousOn (hτ.equiv.isMap.comp down).continuousOn
  · exact (Continuous.continuousOn (by fun_prop)).prodMk (continuous_snd.comp_continuousOn
      (inverse.comp down').continuousOn)
  · obtain ⟨hz, hy⟩ : |b.2.1| < 1 ∧ ‖b.2.2‖ < 1 := max_lt_iff.1 hb.2
    exact ⟨hz, norm_above hb.1 hz, (right _ (down'.mapsTo hb)).2.trans_lt hy⟩
  · have : (shadow a.1, (τ (shadow a.1, a.2)).2) = τ (shadow a.1, a.2) := Prod.ext (hτ.fst _ (down.mapsTo ha)).symm rfl
    simp [toSleeve, toRing, this, left _ (down.mapsTo ha)]
  · simp [toSleeve, toRing, (right _ (down'.mapsTo hb)).1]

theorem isOpenEmb_toRing : IsOpenEmb (toRing τ) sleeve ring :=
  let ⟨f, g, left, right⟩ := hτ.homeomorphism
  .of_inverse f.1 g.1 f.2 g.2 left right (.refl _)

theorem isOpenEmb_toSleeve : IsOpenEmb (toSleeve τ) ring sleeve :=
  let ⟨f, g, left, right⟩ := hτ.homeomorphism
  .of_inverse g.1 f.1 g.2 f.2 right left (.refl _)

theorem toRing_zero (hx : ‖x‖ = 1) (hz : |x 2| < 1) : toRing τ (x, 0) = (shadow x, x 2, 0) := by
  simpa [toRing] using hτ.norm_toRing (a := (x, 0)) ⟨hz, mem_tube_zero hx one_pos⟩

theorem spin_zero (hx : ‖x‖ = 1) (hz : |x 2| < 1) : spin τ j (x, 0) = toSleeve τ (shadow x, j (x 2, 0)) := by
  rw [spin, ite_eq_left hz, hτ.toRing_zero hx hz]

variable (hj : IsLongKnot j)
include hj

/-- Near the caps nothing changes. -/
theorem spin_ends (far : 3 / 5 < |x 2|) : ∀ᶠ a in 𝓝 (x, 0), a ∈ tube 1 → a = spin τ j a := by
  obtain ⟨ε, pos, near⟩ := Metric.eventually_nhds_iff.1 (hj.ends _ far)
  refine Metric.eventually_nhds_iff.2 ⟨ε, pos, fun a close ha => (ite_eq_right_iff.2 fun hz => ?_).symm⟩
  rw [dist_eq_norm] at close
  rw [near, hτ.homeomorphism.2.2.1 a ⟨hz, ha⟩]
  rw [dist_eq_norm]
  refine (max_le_max (norm_le_pi_norm (a.1 - x) 2) ?_).trans_lt close
  simp [hτ.norm_toRing ⟨hz, ha⟩]

theorem isLocalEmbAt_spin (hx : ‖x‖ = 1) : IsLocalEmbAt (spin τ j) (tube 1) (tube 1) (x, 0) := by
  have mem : (x, (0 : R 2)) ∈ tube 1 := mem_tube_zero hx one_pos
  rcases lt_or_ge |x 2| 1 with hz | cap
  · have isOpen : IsOpenIn {w : ℝ × R 2 | ‖w‖ < 1} univ := .of_isOpen (isOpen_lt continuous_norm continuous_const)
      (subset_univ _)
    have hu := (norm_shadow hz).2 hx
    have tie := ((hj.isLocalEmb (x 2)).restrict isOpen isOpen (by simpa) (hj.norm_lt_iff.2 hz)).prod_left
      (P := {u | ‖u‖ = 1}) hu
    have back := (hτ.isOpenEmb_toSleeve.isLocalEmbAt (x := (shadow x, j (x 2, 0))) ⟨hu, hj.norm_lt_iff.2 hz⟩).comp
      (f := fun b : R 2 × ℝ × R 2 => (b.1, j b.2)) (x := (shadow x, x 2, 0)) tie
    rw [← hτ.toRing_zero hx hz] at back
    refine ((back.comp (hτ.isOpenEmb_toRing.isLocalEmbAt ⟨hz, mem⟩)).congr (.of_forall fun a ha => ?_)).enlarge
      isOpenIn_sleeve isOpenIn_sleeve
    exact (ite_eq_left ha.1).symm
  · exact ((IsOpenEmb.inclusion (.refl _)).isLocalEmbAt mem).congr (hτ.spin_ends hj (by linarith))

/-- A point of the cylinder goes to a point of the long knot in one of the balls, and a point of a cap stays. -/
theorem spin_cases (hx : ‖x‖ = 1) :
    spin τ j (x, 0) ∈ sleeve ∧ toRing τ (spin τ j (x, 0)) = (shadow x, j (x 2, 0)) ∨
      spin τ j (x, 0) ∉ sleeve ∧ spin τ j (x, 0) = (x, 0) := by
  by_cases hz : |x 2| < 1
  · have mem : (shadow x, j (x 2, 0)) ∈ ring := ⟨(norm_shadow hz).2 hx, hj.norm_lt_iff.2 hz⟩
    rw [hτ.spin_zero hx hz]
    exact .inl ⟨hτ.isOpenEmb_toSleeve.mapsTo mem, hτ.homeomorphism.2.2.2 _ mem⟩
  · rw [spin, ite_eq_right hz]
    exact .inr ⟨fun h => hz h.1, rfl⟩

/-- The twist spin is an embedded 2-sphere with a product neighbourhood. -/
theorem exists_isPLEmb_spin : ∃ r > 0, IsPLEmb (spin τ j) (tube r) (tube 1) := by
  obtain ⟨W, hW, sub, emb⟩ := exists_isOpenEmb_of_local (f := spin τ j) (A := tube 1) (N := tube 1) isCompact_zeroSection
    (by
      rintro ⟨x, _⟩ ⟨hx : ‖x‖ = 1, rfl⟩ ⟨x', _⟩ ⟨hx' : ‖x'‖ = 1, rfl⟩ eq
      obtain ⟨mem, e⟩ | ⟨mem, e⟩ := eq ▸ hτ.spin_cases hj hx <;> obtain ⟨mem', e'⟩ | ⟨mem', e'⟩ := hτ.spin_cases hj hx'
      · obtain ⟨same, knot⟩ := Prod.mk.inj (e.symm.trans e')
        rw [← above_shadow x, ← above_shadow x', same, hj.injective knot]
      exacts [(mem' mem).elim, (mem mem').elim, e.symm.trans e'])
    (by rintro ⟨x, _⟩ ⟨hx, rfl⟩; exact hτ.isLocalEmbAt_spin hj hx)
  obtain ⟨r, pos, thin⟩ := exists_tube_subset hW fun x hx => sub ⟨hx, rfl⟩
  have inside : (tube (min r 1) : Set (R 3 × R 2)) ⊆ W ∩ tube 1 :=
    subset_inter ((tube_mono (min_le_left _ _)).trans thin) (tube_mono (min_le_right _ _))
  have := hτ.equiv.isSemilinear
  have := hj.isSemilinear
  exact ⟨min r 1, lt_min pos one_pos,
    emb.restrict (inter_eq_left.2 inside ▸ (isOpenIn_tube (min_le_right r 1)).restrict inter_subset_right), by semilinear⟩

/-- Over the cylinder, the complement of the twist spin is a circle times the complement of the long knot. -/
theorem notMem_spin_iff (ha : a ∈ sleeve) : a ∉ spin τ j '' zeroSection ↔ (toRing τ a).2 ∈ arcComplement j := by
  obtain ⟨hu, hw⟩ := hτ.isOpenEmb_toRing.mapsTo ha
  refine ⟨fun no => ⟨hw, fun z eq => no ?_⟩, ?_⟩
  · have hz : |z| < 1 := hj.norm_lt_iff.1 (eq ▸ hw)
    refine ⟨(above (toRing τ a).1 z, 0), ⟨norm_above hu hz, rfl⟩, ?_⟩
    rw [hτ.spin_zero (norm_above hu hz) hz, shadow_above, above_two, eq, hτ.homeomorphism.2.2.1 a ha]
  · rintro h ⟨⟨x, _⟩, ⟨hx, rfl⟩, rfl⟩
    exact h.2 (x 2) (congrArg Prod.snd ((hτ.spin_cases hj hx).resolve_right fun h => h.1 ha).2).symm

/-- Near the caps, the twist spin is the core of the tube. -/
theorem notMem_spin_iff_of_far (ha : a ∈ tube 1) (far : 3 / 5 < |a.1 2|) : a ∉ spin τ j '' zeroSection ↔ a.2 ≠ 0 := by
  by_cases hz : |a.1 2| < 1
  · rw [hτ.notMem_spin_iff hj ⟨hz, ha⟩]
    refine (hj.mem_arcComplement (y := (toRing τ a).2.2) far).trans ?_
    rw [← norm_pos_iff, hτ.norm_toRing ⟨hz, ha⟩, norm_pos_iff, and_iff_right ⟨hz, ha.2⟩]
  · refine not_congr ⟨?_, fun zero => ⟨a, ⟨ha.1, zero⟩, ite_eq_right hz⟩⟩
    rintro ⟨⟨x, _⟩, ⟨hx, rfl⟩, rfl⟩
    exact congrArg Prod.snd ((hτ.spin_cases hj hx).resolve_left fun h => hz h.1.1).2

end IsTwist

end FourSphere.TwistSpin
