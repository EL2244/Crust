import FourSphere.Triangulation.Algorithm
import FourSphere.Triangulation.Cube
import FourSphere.Definitions.Knots

/-!
# From a framed sphere in `ℝ⁴` to a 2-knot as an algorithm receives it

The algorithm scales the sphere into a chart of the boundary of the 5-simplex, triangulates the pair, and puts the
coordinates of the vertices over a common denominator. The framing shows that the knot is locally flat.
-/
noncomputable section

namespace FourSphere

open Complexity Set Metric

/-! ## The data -/

theorem exists_common_denominator {ι : Type} [Fintype ι] {x : ι → ℝ} (rational : ∀ i, IsRational (x i))
    (nonneg : ∀ i, 0 ≤ x i) : ∃ (a : ι → ℕ) (d : ℕ), ∀ i, x i = a i / d := by
  choose q eq using fun i => isRational_iff.1 (rational i)
  choose k hk using fun i => Finset.dvd_prod_of_mem (fun i => (q i).den) (Finset.mem_univ i)
  have pos : 0 < ∏ i, (q i).den := Finset.prod_pos fun i _ => (q i).den_pos
  choose a ha using fun i => Int.eq_ofNat_of_zero_le (Rat.num_nonneg.2 (show 0 ≤ q i by exact_mod_cast eq i ▸ nonneg i))
  refine ⟨fun i => a i * k i, ∏ i, (q i).den, fun i => ?_⟩
  have : (k i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 fun zero => by rw [hk i, zero] at pos; omega
  rw [hk i, eq, Rat.cast_def, ha]
  push_cast
  exact (mul_div_mul_right _ _ this).symm

/-- The table lists the coordinates of the first `n` points, over the denominator `d`. -/
def Tabulates {k : ℕ} (n : ℕ) (p : ℕ → R k) (table : List (List ℕ)) (d : ℕ) : Prop :=
  table.length = n ∧ ∀ v ∈ List.range n,
    (table[v]?.getD []).length = k ∧ ∀ i : Fin k, p v i = ((table[v]?.getD [])[i.1]?.getD 0 : ℕ) / d

theorem exists_tabulates {k n : ℕ} {p : ℕ → R k} (rational : ∀ v, IsRational (p v)) (nonneg : ∀ v < n, ∀ i, 0 ≤ p v i) :
    ∃ t : List (List ℕ) × ℕ, Tabulates n p t.1 t.2 := by
  obtain ⟨a, d, eq⟩ := exists_common_denominator (x := fun j : Fin n × Fin k => p j.1 j.2) (by semilinear)
    fun j => nonneg _ j.1.2 _
  refine ⟨(List.ofFn fun v => List.ofFn fun i => a (v, i), d), by simp, fun v hv => ?_⟩
  rw [List.mem_range] at hv
  simpa [hv] using fun i => eq (⟨v, hv⟩, i)

theorem Tabulates.place {k n : ℕ} {p : ℕ → R k} {P : PlacedPair} (h : Tabulates n p P.numerators P.denominator) :
    P.place = pad ∘ combination n p := by
  funext x i
  simp only [PlacedPair.place, h.1, Function.comp_apply, combination, map_sum, map_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, List.getD_eq_getElem?_getD]
  refine Finset.sum_congr rfl fun v hv => congrArg _ ?_
  obtain ⟨length, eq⟩ := h.2 v (List.mem_range.2 (Finset.mem_range.1 hv))
  rcases lt_or_ge i k with hi | hi
  · exact ((pad_apply _ ⟨i, hi⟩).trans (eq _)).symm
  · rw [pad_of_le _ hi, List.getElem?_eq_none (length.trans_le hi)]; simp

/-- An algorithm subdivides the boundary of the 5-simplex so that a given compact set is a subcomplex. -/
theorem exists_placedPair {α : Type} [Coded α] {C : α → Set (R 6)} (hC : Effective C) (sub : ∀ a, C a ⊆ sphereModel 4)
    (compact : ∀ a, IsCompact (C a)) : ∃ P : α → PlacedPair, TuringComputable P ∧ ∀ a,
      BijOn (P a).place (P a).complex.space (standardSphere 4) ∧ (P a).subcomplex.faces ⊆ (P a).complex.faces ∧
      (P a).knot = pad '' C a := by
  obtain ⟨K, K', n, p, hK, hK', hn, hp, h⟩ :=
    exists_triangulation_pair (N := fun _ : α => sphereModel 4) (by semilinear) hC sub
      (fun _ => isCompact_sphereModel) compact
  obtain ⟨t, ht, table⟩ := search (fun a (t : List (List ℕ) × ℕ) => Tabulates (n a) (p a) t.1 t.2) (by semilinear)
    fun a => exists_tabulates (fun v => hp.isRational (a, v)) fun v hv => ((h a).2.2.2 v hv).1
  refine ⟨fun a => ⟨K a, K' a, (t a).1, (t a).2⟩, ?_, fun a => ?_⟩
  · show TuringComputable fun a => (K a, K' a, (t a).1, (t a).2)
    computable
  · obtain ⟨subset, whole, part, -⟩ := h a
    rw [PlacedPair.knot, Tabulates.place (P := ⟨K a, K' a, (t a).1, (t a).2⟩) (table a), image_comp]
    exact ⟨isPLHomeomorphism_sphereModel.bijOn.comp whole.bijOn, subset, congrArg _ part.bijOn.image_eq⟩

/-! ## A framed sphere is a locally flat PL sphere -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coords E] {N : Set E} {S : Unit → R 3 × R 2 → E}

theorem IsFramed.core_plHomeomorphic (h : IsFramed N S) : PLHomeomorphic (core S) (standardSphere 2) := by
  obtain ⟨r, h⟩ := h
  have inside : MapsTo (fun x : R 3 => (x, (0 : R 2))) {x | ‖x‖ = 1} (tube r) := fun _ hx => mem_tube_zero hx h.pos
  have : IsPLEquiv (fun x => S () (x, 0)) {x | ‖x‖ = 1} (core S) :=
    .of_bijOn (by semilinear) (by semilinear) Cube.isCompact
    ((h.emb ()).continuousOn.comp (Continuous.continuousOn (by fun_prop)) inside)
    ⟨fun x hx => ⟨(), x, hx, rfl⟩, fun x hx y hy e => congrArg Prod.fst ((h.emb ()).injOn (inside hx) (inside hy) e),
      fun _ ⟨_, h⟩ => h⟩
  exact this.plHomeomorphic.symm.trans (Cube.isPLEquiv.plHomeomorphic.trans ⟨_, isPLHomeomorphism_sphereModel⟩)

/-- Near a point of its core, the model tube has coordinates in which the core is a plane. -/
theorem exists_flat_coordinates {x : R 3} (hx : ‖x‖ = 1) {r : ℝ} (pos : 0 < r) (rational : IsRational r) :
    ∃ (V : Set (R 4)) (φ : R 4 → R 3 × R 2), IsSemilinear V ∧ IsOpen V ∧ IsPLEmb φ V (tube r) ∧ (x, 0) ∈ φ '' V ∧
      ∀ y, (φ y).2 = 0 ↔ y 2 = 0 ∧ y 3 = 0 := by
  obtain ⟨U, ψ, hU, isOpen, emb, c, hc, eq⟩ : ∃ (U : Set (R 2)) (ψ : R 2 → R 3),
      IsSemilinear U ∧ IsOpen U ∧ IsPLEmb ψ U {x | ‖x‖ = 1} ∧ x ∈ ψ '' U := by
    obtain ⟨g, hg, left, -⟩ := Cube.isPLEquiv.symm
    obtain ⟨U, ψ, hU, isOpen, emb, c, hc, eq⟩ := sphereModel_exists_emb (Cube.isPLEquiv.mapsTo hx)
    exact ⟨U, _, hU, isOpen, hg.toIsPLEmb.comp emb, c, hc, (congrArg g eq).trans (left x hx)⟩
  obtain ⟨g, hg, left⟩ := emb.exists_inverse hU
  obtain ⟨W, hW, image⟩ := emb.isOpenIn_image
  let split (y : R 4) : R 2 × R 2 := (fun i => y (Fin.castAdd 2 i), fun i => y (Fin.natAdd 2 i))
  have cont : Continuous split := by unfold split; fun_prop
  obtain ⟨join, cont', split_join, join_split⟩ :
      ∃ join, Continuous join ∧ (∀ a, split (join a) = a) ∧ ∀ y, join (split y) = y :=
    let e := Fin.appendHomeomorph (X := ℝ) 2 2
    ⟨e, e.continuous, e.left_inv, e.right_inv⟩
  refine ⟨split ⁻¹' U ×ˢ {y | ‖y‖ < r}, fun y => (ψ (split y).1, (split y).2), by semilinear,
    (isOpen.prod (isOpen_lt continuous_norm continuous_const)).preimage cont, ⟨?_, by semilinear⟩,
    ⟨join (c, 0), by simp [split_join, hc, pos], by simp [split_join, eq]⟩,
    fun y => funext_iff.trans Fin.forall_fin_two⟩
  refine .of_inverse (g := fun a => join (g a.1, a.2)) (B := (ψ '' U) ×ˢ {y | ‖y‖ < r})
    ((emb.continuousOn.comp cont.fst.continuousOn fun _ h => h.1).prodMk cont.snd.continuousOn)
    (cont'.comp_continuousOn ((hg.continuousOn.comp continuous_fst.continuousOn fun _ h => h.1).prodMk
      continuous_snd.continuousOn))
    (fun y h => ⟨mem_image_of_mem ψ h.1, h.2⟩) ?_ (fun y h => by simp only [left _ h.1]; exact join_split y) ?_
    ⟨Prod.fst ⁻¹' W, hW.preimage continuous_fst, image ▸ Set.ext fun _ => and_assoc⟩
  · rintro ⟨_, y⟩ ⟨⟨u, hu, rfl⟩, hy⟩
    simpa only [mem_preimage, split_join, left u hu] using ⟨hu, hy⟩
  · rintro ⟨_, y⟩ ⟨⟨u, hu, rfl⟩, -⟩
    simp only [split_join, left u hu]

theorem IsFramed.locallyFlat (h : IsFramed N S) {z : E} (hz : z ∈ core S) :
    ∃ χ : R 4 → E, IsChart χ N ∧ χ 0 = z ∧ ∀ y ∈ ball 0 1, χ y ∈ core S ↔ y 2 = 0 ∧ y 3 = 0 := by
  obtain ⟨s, h⟩ := h
  obtain ⟨r, pos, lt⟩ := exists_rat_btwn h.pos
  have emb := (h.mono pos lt.le).emb ()
  obtain ⟨_, x, hx, rfl⟩ := hz
  obtain ⟨V, φ, hV, isOpen, hφ, ⟨c, hc, centre⟩, flat⟩ := exists_flat_coordinates hx pos (by semilinear)
  obtain ⟨ε, small, sub⟩ := Metric.isOpen_iff.1 isOpen c hc
  refine ⟨_, (emb.comp hφ).isChart hV (isChart_similarity c small sub), by simp [centre], fun y hy => ?_⟩
  have mem {a} (ha : a ∈ tube r) : S () a ∈ core S ↔ a.2 = 0 :=
    ⟨fun ⟨_, x, hx, e⟩ => emb.injOn (mem_tube_zero hx pos) ha e ▸ rfl, fun e => ⟨(), a.1, ha.1, e ▸ rfl⟩⟩
  refine (mem (hφ.mapsTo (sub (by simpa only [mul_one] using similarity_mapsTo c small hy)))).trans ?_
  simp [flat, (flat c).1 (congrArg Prod.snd centre), ne_of_gt small]

/-! ## Fitting into a chart -/

/-- A PL embedding that is the identity on a ball squeezes any larger ball into the ball of twice the radius. -/
theorem exists_squeeze_into_ball {n : ℕ} {r : ℕ} (pos : 0 < r) (s : ℝ) :
    ∃ g : R n → R n, IsPLEmb g (ball 0 s) (ball 0 (2 * r)) ∧ ∀ x ∈ ball 0 r, g x = x := by
  have one : (1 : ℝ) ≤ r := by exact_mod_cast pos
  obtain ⟨k, hk⟩ := exists_nat_gt (max s 0)
  have hk₀ : (0 : ℝ) < k := (le_max_right ..).trans_lt hk
  let clamp (t : ℝ) : ℝ := max (-(r : ℝ)) (min r t)
  let scale (c : ℝ) (x : R n) : R n := fun i => clamp (x i) + c * (x i - clamp (x i))
  have cont (c) : Continuous (scale c) := by unfold scale clamp; fun_prop
  have inverse {c d : ℝ} (hc : 0 < c) (e : d * c = 1) (x) : scale d (scale c x) = x := funext fun i => by
    have : clamp (scale c x i) = clamp (x i) := by
      have up := mul_nonneg_iff_of_pos_left (b := x i - clamp (x i)) hc
      have strict := mul_pos_iff_of_pos_left (b := x i - clamp (x i)) hc
      show clamp (clamp (x i) + c * (x i - clamp (x i))) = _
      generalize c * (x i - clamp (x i)) = u at up strict
      simp only [clamp] at up strict ⊢
      generalize (r : ℝ) = ρ at up strict one
      clear * - up strict one
      grind
    show clamp (scale c x i) + d * (scale c x i - clamp (scale c x i)) = _
    rw [this]
    linear_combination (x i - clamp (x i)) * e
  have whole : IsOpenEmb (scale (k : ℝ)⁻¹) univ univ := .of_inverse (cont _).continuousOn (cont k).continuousOn
    (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) (fun x _ => inverse (inv_pos.2 hk₀) (mul_inv_cancel₀ hk₀.ne') x)
    (fun x _ => inverse hk₀ (inv_mul_cancel₀ hk₀.ne') x) (.refl _)
  have bound {x : R n} {s} (hx : x ∈ ball 0 s) (i) : |x i| < s :=
    (norm_le_pi_norm x i).trans_lt (mem_ball_zero_iff.1 hx)
  refine ⟨scale (k : ℝ)⁻¹, ⟨(whole.restrict (.of_isOpen isOpen_ball (subset_univ _))).codRestrict (subset_univ _)
    fun x hx => mem_ball_zero_iff.2 ((pi_norm_lt_iff (by linarith)).2 fun i => ?_), by semilinear⟩,
    fun x hx => funext fun i => ?_⟩
  · obtain ⟨inner, outer⟩ : |clamp (x i)| ≤ r ∧ |x i - clamp (x i)| ≤ |x i| := by
      simp only [clamp]
      generalize (r : ℝ) = ρ at one
      clear * - one
      grind
    have : |(k : ℝ)⁻¹ * (x i - clamp (x i))| < 1 := by
      rw [abs_mul, abs_of_pos (inv_pos.2 hk₀), inv_mul_lt_one₀ hk₀]
      linarith [bound hx i, le_max_left s 0]
    exact (abs_add_le _ _).trans_lt (by linarith)
  · obtain ⟨lower, upper⟩ := abs_lt.1 (bound hx i)
    simp [scale, clamp, lower.le, upper.le]

/-- A semilinear map takes bounded sets to bounded sets. -/
theorem IsSemilinearMap.exists_mapsTo_ball {m n : ℕ} {f : R m → R n} (hf : IsSemilinearMap f) (r : ℝ) :
    ∃ s, MapsTo f (ball 0 r) (ball 0 s) := by
  classical
  obtain ⟨l, cover, affine⟩ := hf.exists_affine_pieces
  obtain ⟨s, hs⟩ := ((Filter.eventually_all_finset l.toFinset (l := Filter.atTop)
    (p := fun C (s : ℝ) => ∀ x ∈ ball 0 r, x ∈ C → ‖f x‖ < s)).2 fun C hC => by
      obtain ⟨-, -, A, b, eq⟩ := affine C (List.mem_toFinset.1 hC)
      obtain ⟨t, ht⟩ := (isCompact_closedBall (0 : R m) r).exists_bound_of_continuousOn
        (A.continuous_on_pi.fun_add (continuous_const (y := b))).continuousOn
      exact (Filter.eventually_gt_atTop t).mono fun s lt x hx mem =>
        eq x mem ▸ (ht x (ball_subset_closedBall hx)).trans_lt lt).exists
  exact ⟨s, fun x hx => let ⟨C, hC, mem⟩ := cover x; mem_ball_zero_iff.2 (hs C (List.mem_toFinset.2 hC) x hx mem)⟩

/-- **An algorithm writes down the knots of an effective family.** Each lies in a chart of `S⁴` as it lay in `ℝ⁴`,
and is unknotted if it bounded a flat ball there. -/
theorem exists_computable_twoKnots {α : Type} [Coded α] {C : α → Set (R 4)} (hC : Effective C)
    (framed : ∀ a, ∃ S : Unit → R 3 × R 2 → R 4, IsFramed univ S ∧ core S = C a) :
    ∃ K : α → TwoKnot, TuringComputable K ∧ ∀ a,
      (∃ (r : ℝ) (χ : R 4 → ℕ → ℝ), IsOpenEmb χ (ball 0 r) (standardSphere 4) ∧
        C a ⊆ ball 0 r ∧ (K a).1.knot = χ '' C a) ∧
      ∀ f : R 4 → R 4, IsPLEmb f (ball 0 1) univ → C a = f '' {y | y 3 = 0 ∧ ‖y‖ = 1 / 2} → (K a).1.IsUnknotted := by
  choose S framed eq using framed
  obtain ⟨r, hr, fits⟩ := search (fun a (r : ℕ) => 0 < r ∧ C a ⊆ ball 0 r) (by semilinear) fun a => by
    obtain ⟨s, hs⟩ := (IsCompact.isBounded (eq a ▸ (framed a).isCompact_core)).exists_norm_le
    obtain ⟨r, lt⟩ := exists_nat_gt s
    exact ⟨r + 1, r.succ_pos, fun x hx => mem_ball_zero_iff.2 (by push_cast; linarith [hs x hx])⟩
  have pos (a) : (0 : ℝ) < r a := by exact_mod_cast (fits a).1
  have inside (a) : C a ⊆ ball 0 (2 * r a) := (fits a).2.trans (ball_subset_ball (by linarith [pos a]))
  obtain ⟨χ, hχ, chart⟩ : ∃ χ : α → R 4 → R 6, EffectiveMap χ ∧
      ∀ a, IsPLEmb (χ a) (ball 0 (2 * r a)) (sphereModel 4) := by
    obtain ⟨χ, chart⟩ := sphereModel_exists_ball 4
    refine ⟨fun a => χ ∘ fun x => 0 + (2 * r a : ℝ)⁻¹ • x, by semilinear, fun a => chart.comp ⟨?_, by semilinear⟩⟩
    have := mul_pos two_pos (pos a)
    exact isOpenEmb_similarity 0 (inv_pos.2 this) (by rw [inv_mul_cancel₀ this.ne'])
  have placed (a) : IsFramed (sphereModel 4) fun i => χ a ∘ S a i :=
    ((framed a).restrict (.of_isOpen isOpen_ball (subset_univ _)) (eq a ▸ inside a)).map (chart a)
  have image (a) : (core fun i => χ a ∘ S a i) = χ a '' C a := by rw [core_comp, eq]
  obtain ⟨P, hP, h⟩ := exists_placedPair (C := fun a => core fun i => χ a ∘ S a i) (by simp only [image]; semilinear)
    (fun a => (placed a).core_subset) fun a => (placed a).isCompact_core
  have same := isPLHomeomorphism_sphereModel (n := 4)
  have finite : IsFiniteDimensional (standardSphere 4) := SimplicialComplex.isFiniteDimensional _
  have isKnot (a) : (P a).IsTwoKnot := by
    obtain ⟨subdivides, subset, knot⟩ := h a
    refine ⟨subdivides, subset, ?_, ?_⟩ <;> rw [knot]
    · exact (PLHomeomorphic.symm ⟨_, same.subset (placed a).core_subset⟩).trans (placed a).core_plHomeomorphic
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨ψ, hψ, rfl, flat⟩ := (placed a).locallyFlat hz
    exact ⟨_, same.isChart (.of_coords _) finite hψ, rfl, fun y hy =>
      (Function.LeftInverse.injective truncate_pad).mem_set_image.trans (flat y hy)⟩
  refine ⟨fun a => ⟨P a, isKnot a⟩, hP, fun a =>
    ⟨⟨_, _, (same.isOpenEmb (.of_coords _) finite).comp (chart a).toIsOpenEmb,
    inside a, by rw [image_comp, ← image]; exact (h a).2.2⟩, fun f hf bounds => ?_⟩⟩
  obtain ⟨s, maps⟩ := hf.isSemilinear.exists_mapsTo_ball 1
  obtain ⟨g, hg, fixes⟩ := exists_squeeze_into_ball (n := 4) (fits a).1 s
  refine ⟨_, same.isChart (.of_coords _) finite
    ((chart a).comp (hg.comp (hf.codRestrict (subset_univ _) maps))).isChart_self, (h a).2.2.trans ?_⟩
  rw [image, image_comp, image_comp, image_comp, ← bounds,
    EqOn.image_eq (f₁ := g) (f₂ := id) fun x hx => fixes x ((fits a).2 hx), image_id]

end FourSphere
