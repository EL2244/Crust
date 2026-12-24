import MappingClasses.Periodic.Counting.Goals

/-!
# A Lefschetz formula for periodic classes

The points that a periodic class fixes are its lifts of finite order, up to conjugation by deck transformations. We
count those that lie in a given set `S` of lifts, by looking at how the class moves the triangles of an arbitrary
triangulation.

For each lift, draw an arrow across every edge towards the goal of the lift (`Goals`). These arrows leave every triangle
across exactly one side, except the home of a rotation. Draw a second set of arrows, which point from each triangle to
where the lift takes it. On a given edge the two differ for only finitely many lifts. Adding up the differences, once by
triangles and once by edges, gives the formula.
-/

noncomputable section

namespace MappingClasses.Lefschetz

open Equiv Triangulation

variable {T : Triangulation} {h φ δ : Perm Cusp} {S : Set (Perm Cusp)} {E M : Chord} {x y z : Cusp} {n : ℕ}

/-- `μ` is a cellular approximation of `h` on the dual tree: it maps triangles to triangles, and acts on the deck group
as `h` does. -/
structure IsApproximation (T : Triangulation) (h : Perm Cusp) (μ : Chord → Chord) : Prop where
  farey : ∀ {E : Chord}, Farey E.1 E.2 → Farey (μ E).1 (μ E).2
  next : ∀ {x y z}, FareyTriangle x y z → μ (y, z) = μ (x, y)
  smul : ∀ {E : Chord}, Farey E.1 E.2 → ∀ δ ∈ T.deck, μ (δ • E) = (h * δ * h⁻¹) • μ E

/-- One if the triangle of `M` lies on the left of `E`, unless `M = E`. With this exception, the sum over the sides of a
triangle is always `2`. -/
private def inward (M E : Chord) : ℤ := side M E - if M = E then 1 else 0

private theorem inward_triangle (hM : Farey M.1 M.2) (t : FareyTriangle x y z) :
    inward M (x, y) + inward M (y, z) + inward M (z, x) = 2 := by
  have := side_triangle hM t
  simp only [inward]
  omega

private theorem IsSelection.inward_goal_triangle (H : IsSelection T h n S) (hφ : φ ∈ S) (t : FareyTriangle x y z) :
    inward (goal T n φ (x, y)) (x, y) + inward (goal T n φ (y, z)) (y, z) + inward (goal T n φ (z, x)) (z, x) = 2 := by
  unfold goal
  split_ifs with pow
  · exact inward_triangle (farey_smul (home_spec T φ).1 farey_base) t
  have mem := H.pow_mem_deck hφ
  generalize φ ^ n = τ at pow mem
  have moves {x y} (e : Farey x y) : (τ x, τ y) ≠ (x, y) := fun eq =>
    pow (eq_one_of_mem_deck mem e.ne (congrArg Prod.fst eq) (congrArg Prod.snd eq))
  have under {u v} (eq : (τ x, τ y) = (u, v)) : T.under u v = T.under x y := by cases eq; exact under_apply mem x y
  have ne₁ : (τ x, τ y) ≠ (y, z) := fun eq => T.next_ne _ ((under_next t).symm.trans (under eq))
  have ne₂ : (τ x, τ y) ≠ (z, x) := fun eq => T.next_ne _ ((under eq).trans (under_next t.rotate.rotate)).symm
  have t' := t.map (deck_le_modular mem)
  rw [← inward_triangle (M := (τ x, τ y)) t'.farey t]
  simp only [inward, smul_chord, ite_eq_right (moves t.rotate.farey), ite_eq_right (moves t.rotate.rotate.farey), ite_eq_right ne₁,
    ite_eq_right ne₂, side_next (E := (y, z)) t' t.rotate.farey,
    side_next (E := (z, x)) t'.rotate.rotate t.rotate.rotate.farey]

/-! ## Sums over all lifts -/

/-- A function of a lift and an edge that is invariant under the deck group, and on each edge vanishes for all but
finitely many lifts. -/
private structure IsMass (T : Triangulation) (S : Set (Perm Cusp)) (f : Perm Cusp → Chord → ℤ) : Prop where
  conj : ∀ φ ∈ S, ∀ δ ∈ T.deck, ∀ E : Chord, Farey E.1 E.2 → f (δ * φ * δ⁻¹) (δ • E) = f φ E
  finite : ∀ E : Chord, Farey E.1 E.2 → {φ ∈ S | f φ E ≠ 0}.Finite

private theorem IsMass.hasFiniteSupport {f} (hf : IsMass T S f) (hE : Farey E.1 E.2) :
    Function.HasFiniteSupport fun φ : S => f φ E :=
  ((hf.finite E hE).preimage Subtype.val_injective.injOn).subset fun φ ne => ⟨φ.2, ne⟩

/-- The sum of such a function over all lifts in `S`. It depends only on the edge `e` of the surface. -/
private def mass (T : Triangulation) (S : Set (Perm Cusp)) (f : Perm Cusp → Chord → ℤ) (e : Fin T.size) : ℤ :=
  ∑ᶠ φ : S, f φ (T.liftEdge e)

private theorem IsMass.mass_eq {f} (hf : IsMass T S f) (H : IsSelection T h n S) {e} (lies : T.Over E.1 E.2 e) :
    mass T S f e = ∑ᶠ φ : S, f φ E := by
  obtain ⟨δ, hδ, a, b⟩ := (T.over_liftEdge e).exists_deck lies
  obtain rfl : δ • T.liftEdge e = E := Prod.ext a b
  exact finsum_eq_of_bijective (fun φ => ⟨_, H.conj_mem φ.1 φ.2 δ hδ⟩)
    ⟨fun _ _ eq => Subtype.ext (by simpa using eq), fun φ =>
      ⟨⟨_, H.conj_mem φ.1 φ.2 _ (inv_mem hδ)⟩, Subtype.ext (by simp [mul_assoc])⟩⟩
    fun φ => (hf.conj φ.1 φ.2 δ hδ _ (T.over_liftEdge e).farey).symm

private theorem IsSelection.isMass_goal (H : IsSelection T h n S) :
    IsMass T S fun φ E => if goal T n φ E = E then 1 else 0 := by
  refine ⟨fun φ hφ δ hδ E _ => by simp only [H.goal_conj hφ hδ, smul_left_cancel_iff], fun E hE => ?_⟩
  simp only [ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not]
  obtain none | ⟨φ, hφ, eq⟩ := {φ ∈ S | goal T n φ E = E}.eq_empty_or_nonempty
  · exact none ▸ Set.finite_empty
  obtain ⟨-, rfl⟩ := (H.goal_eq_iff hφ hE).1 eq
  have bij := H.bijOn_conjClass (home_spec T φ).1
  obtain ⟨F, finite, hF⟩ := IsPeriodic.exists_finite_torsion ⟨n, H.pos, H.pow_mem⟩ H.isLift
  refine .of_finite_image ((finite.image T.conjClass).subset ?_) bij.injOn
  rw [bij.image_eq]
  rintro _ ⟨ψ, ⟨hψ, pow⟩, rfl⟩
  obtain ⟨γ, hγ, listed⟩ := hF ψ (H.mem_overgroup hψ) (isOfFinOrder_iff_pow_eq_one.2 ⟨n, H.pos, pow⟩)
  exact ⟨_, listed, conjClass_conj_eq hγ⟩

/-- Each fixed point has one home on the surface. -/
private theorem IsSelection.sum_mass_goal (H : IsSelection T h n S) :
    ∑ e, mass T S (fun φ E => if goal T n φ E = E then 1 else 0) e = (fixedPoints T S n).ncard := by
  refine (Finset.sum_eq_single ⟨0, T.size_pos⟩ (fun e _ ne => ?_) (by simp)).trans ?_
  · refine finsum_eq_zero_of_forall_eq_zero fun φ => ite_eq_right fun eq => ?_
    have lies := T.over_liftEdge e
    rw [← ((H.goal_eq_iff φ.2 lies.farey).1 eq).2] at lies
    exact ne (lies.unique (Over.base.map (home_spec T φ).1))
  · have bij := H.bijOn_conjClass (one_mem _)
    have few := H.isMass_goal.hasFiniteSupport (E := (⊤, 0)) farey_base
    rw [one_smul] at bij
    rw [H.isMass_goal.mass_eq H (E := (⊤, 0)) .base, ← bij.image_eq, bij.injOn.ncard_image,
      finsum_eq_sum _ few, Finset.sum_congr rfl (g := fun _ => 1) fun φ hφ => by simpa using few.mem_toFinset.1 hφ,
      Finset.sum_const, ← Set.ncard_eq_toFinset_card _ few, ← Set.ncard_image_of_injective _ Subtype.val_injective,
      nsmul_one]
    congr 2
    ext φ
    simp [and_comm]

/-- If we sum over the sides of the triangle of each oriented edge, we count everything three times. -/
private theorem IsMass.three_mul_sum {f} (hf : IsMass T S f) (H : IsSelection T h n S) {x y z : Fin T.size → Cusp}
    (lies : ∀ e, T.Over (x e) (y e) e) (t : ∀ e, FareyTriangle (x e) (y e) (z e)) :
    3 * ∑ e, mass T S f e = ∑ e, ∑ᶠ φ : S, (f φ (x e, y e) + f φ (y e, z e) + f φ (z e, x e)) := by
  have : 3 * ∑ e, mass T S f e = ∑ e, (mass T S f e + mass T S f (T.next e) + mass T S f ((T.next * T.next) e)) := by
    simp only [Finset.sum_add_distrib, Equiv.sum_comp _ (mass T S f)]
    omega
  refine this.trans (Finset.sum_congr rfl fun e _ => ?_)
  specialize t e
  have a := hf.hasFiniteSupport (E := (_, _)) t.farey
  have b := hf.hasFiniteSupport (E := (_, _)) t.rotate.farey
  rw [finsum_add_distrib (a.fun_add b) (hf.hasFiniteSupport (E := (_, _)) t.rotate.rotate.farey),
    finsum_add_distrib a b, hf.mass_eq H (E := (_, _)) (lies e), hf.mass_eq H (E := (_, _)) ((lies e).next t),
    Perm.mul_apply, hf.mass_eq H (E := (_, _)) (((lies e).next t).next t.rotate)]

/-! ## Comparing the two sets of arrows

If `h` takes the triangle of `E` to `μ E`, then the lift `φ` takes it to `(φ * h⁻¹) • μ E`. -/

variable {μ : Chord → Chord} {K : Set Chord} {e : Fin T.size}

/-- One if `φ` fixes the triangle of `E`, and `E` is the side by which its image is named. -/
private def stays (h : Perm Cusp) (μ : Chord → Chord) (φ : Perm Cusp) (E : Chord) : ℤ :=
  if (φ * h⁻¹) • μ E = E then 1 else 0

/-- The difference between the two arrows of `φ` at the edge `E`. -/
private def differ (T : Triangulation) (h : Perm Cusp) (n : ℕ) (μ : Chord → Chord) (φ : Perm Cusp) (E : Chord) : ℤ :=
  side ((φ * h⁻¹) • μ E) E - side (goal T n φ E) E

private theorem IsApproximation.image_conj (hμ : IsApproximation T h μ) (hδ : δ ∈ T.deck) (hE : Farey E.1 E.2) :
    (δ * φ * δ⁻¹ * h⁻¹) • μ (δ • E) = δ • (φ * h⁻¹) • μ E := by
  simp only [hμ.smul hE δ hδ, mul_smul, inv_smul_smul]

namespace IsSelection

variable (H : IsSelection T h n S) (hμ : IsApproximation T h μ)
include H

private theorem injOn_smul (hE : Farey E.1 E.2) : Set.InjOn (fun φ => (φ * h⁻¹)⁻¹ • E) S := fun φ a ψ b eq => by
  simpa using T.injOn_smul_chord hE.ne (inv_mem (H.mem φ a)) (inv_mem (H.mem ψ b)) eq

include hμ

private theorem isMass_stays : IsMass T S (stays h μ) where
  conj φ _ δ hδ E hE := by simp only [stays, hμ.image_conj hδ hE, smul_left_cancel_iff]
  finite E hE := (H.finite_smul_mem (Set.finite_singleton (μ E)) hE).subset fun _ ⟨hφ, ne⟩ =>
    ⟨hφ, inv_smul_eq_iff.2 (of_not_not fun a => ne (ite_eq_right (Ne.symm a)))⟩

private theorem isMass_differ : IsMass T S (differ T h n μ) where
  conj φ hφ δ hδ E hE := by
    simp only [differ, hμ.image_conj hδ hE, H.goal_conj hφ hδ, side_smul (preservesOrder_of_mem hδ)]
  finite E hE := by simpa only [differ, sub_ne_zero] using H.finite_side_ne_goal (hμ.farey hE) hE

/-- Added up by triangles, the differences count the fixed triangles less the homes. -/
private theorem sum_mass_differ :
    ∑ e, mass T S (differ T h n μ) e = ∑ e, mass T S (stays h μ) e - (fixedPoints T S n).ncard := by
  obtain ⟨x, y, z, lies, t⟩ : ∃ x y z : Fin T.size → Cusp, (∀ e, T.Over (x e) (y e) e) ∧
      ∀ e, FareyTriangle (x e) (y e) (z e) := ⟨_, _, _, T.over_liftEdge, fun e => (T.over_liftEdge e).farey.triangle⟩
  have few {f} (hf : IsMass T S f) {x y z} (t : FareyTriangle x y z) :=
    ((hf.hasFiniteSupport (E := (x, y)) t.farey).fun_add (hf.hasFiniteSupport (E := (y, z)) t.rotate.farey)).fun_add
      (hf.hasFiniteSupport (E := (z, x)) t.rotate.rotate.farey)
  refine mul_left_cancel₀ (a := 3) (by omega) ?_
  rw [mul_sub, ← H.sum_mass_goal, (H.isMass_differ hμ).three_mul_sum H lies t,
    (H.isMass_stays hμ).three_mul_sum H lies t, H.isMass_goal.three_mul_sum H lies t, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  specialize t e
  rw [← finsum_sub_distrib (few (H.isMass_stays hμ) t) (few H.isMass_goal t)]
  refine finsum_congr fun φ => ?_
  have a := inward_triangle (farey_smul (H.mem φ φ.2) (hμ.farey (E := (_, _)) t.farey)) t
  have b := H.inward_goal_triangle φ.2 t
  simp only [inward, differ, stays, hμ.next t, hμ.next t.rotate] at a b ⊢
  omega

/-- On the two sides of an edge the goals cancel. What is left counts the crossings of the edge with the image of its
dual edge. -/
private theorem flow_eq_mass_differ (lies : T.Over E.1 E.2 e) (hK : K = (fun φ => (φ * h⁻¹)⁻¹ • E) '' S) :
    flow K (μ E) (μ E.swap) = -(mass T S (differ T h n μ) e + mass T S (differ T h n μ) (T.rev e)) := by
  have hd := H.isMass_differ hμ
  have hE := lies.farey
  have hE' : Farey E.swap.1 E.swap.2 := hE.symm
  rw [hd.mass_eq H lies, hd.mass_eq H (E := E.swap) lies.rev,
    ← finsum_add_distrib (hd.hasFiniteSupport hE) (hd.hasFiniteSupport hE'), ← finsum_neg_distrib, flow]
  simp only [← finsum_eq_if]
  rw [hK, finsum_mem_image (H.injOn_smul hE), ← finsum_set_coe_eq_finsum_mem]
  refine finsum_congr fun φ => ?_
  have mem := H.mem φ φ.2
  have back (M) : side M ((φ.1 * h⁻¹)⁻¹ • E) = side ((φ.1 * h⁻¹) • M) E := by
    rw [← side_smul (preservesOrder_of_mem mem), smul_inv_smul]
  have : side (goal T n φ E.swap) E.swap = 1 - side (goal T n φ E) E := by
    by_cases left : OnLeft (goal T n φ E) E <;> simp [side, H.onLeft_goal_swap φ.2 hE, left]
  simp only [back, differ, this, side_swap (farey_smul mem (hμ.farey hE')) hE]
  omega

open Classical in
/-- At most one lift fixes a given triangle. -/
private theorem ite_eq_mass_stays (lies : T.Over E.1 E.2 e) (hK : K = (fun φ => (φ * h⁻¹)⁻¹ • E) '' S) :
    (if μ E ∈ K then 1 else 0) = mass T S (stays h μ) e := by
  have := finsum_mem_image (f := fun F => if μ E = F then (1 : ℤ) else 0) (H.injOn_smul lies.farey)
  rw [← hK, finsum_eq_single _ (μ E) fun F ne => by simp [ne.symm], ite_eq_left rfl, finsum_eq_if,
    ← finsum_set_coe_eq_finsum_mem] at this
  simp only [(H.isMass_stays hμ).mass_eq H lies, this, eq_inv_smul_iff]
  rfl

open Classical in
/-- **The Lefschetz formula.** Take a lift `E e` of each oriented edge, and let `K e` consist of its translates
`δ⁻¹ • E e` with `δ * h ∈ S`. The fixed points are counted by the triangles that `μ` fixes, and by the signed crossings
of the edges with the images of their dual edges. -/
theorem two_mul_ncard_fixedPoints {E : Fin T.size → Chord} (lies : ∀ e, T.Over (E e).1 (E e).2 e)
    {K : Fin T.size → Set Chord} (hK : ∀ e, K e = (fun φ => (φ * h⁻¹)⁻¹ • E e) '' S) :
    2 * ((fixedPoints T S n).ncard : ℤ) =
      ∑ e, (2 * (if μ (E e) ∈ K e then 1 else 0) + flow (K e) (μ (E e)) (μ (E e).swap)) := by
  have triangles := H.sum_mass_differ hμ
  have edges (e) := H.flow_eq_mass_differ hμ (lies e) (hK e)
  have fixed (e) := H.ite_eq_mass_stays hμ (lies e) (hK e)
  simp only [edges, fixed, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
    Equiv.sum_comp T.rev (mass T S (differ T h n μ))]
  omega

end IsSelection

end MappingClasses.Lefschetz
