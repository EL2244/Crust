import MappingClasses.Curves.Beside

/-!
# Curves with a finite orbit

A curve that crosses none of its images has a finite orbit, since a curve system has few curves. If a simple arc has a
finite orbit, then so have the paths beside it, and it follows that this does not happen under a pseudo-Anosov class.
Conversely, if all curves have finite orbits, then so have all simple arcs, and the class is periodic. These are the
elementary parts of Fact 6.3, and they need no laminations.
-/

noncomputable section

namespace MappingClasses

open Equiv

namespace Triangulation

/-- All lifts, in both directions, of all images of `γ` under the powers of `f`. -/
def curveOrbit (T : Triangulation) (f γ : Perm Cusp) : Set (Perm Cusp) :=
  T.saturate (Set.range fun n : ℕ => f ^ n * γ * (f ^ n)⁻¹)

variable {T T' : Triangulation} {β γ δ ψ f f' : Perm Cusp} {a : Chord} {n : ℕ} {x y : Cusp}

theorem SameCurve.pow_mul (h : T.SameCurve γ (f ^ n * γ * (f ^ n)⁻¹)) (hf : IsLift T T f) (k : ℕ) :
    T.SameCurve γ (f ^ (n * k) * γ * (f ^ (n * k))⁻¹) := by
  induction k with
  | zero => simpa using SameCurve.refl γ
  | succ k ih => simpa [Nat.mul_succ, pow_add, mul_assoc] using ih.trans (h.conj (hf.pow (n * k)))

theorem HasFiniteOrbit.inv (h : T.HasFiniteOrbit f γ) : T.HasFiniteOrbit f γ⁻¹ :=
  ⟨h.1.inv, h.2.imp fun _ h => ⟨h.1, by simpa only [conj_inv] using h.2.inv⟩⟩

/-- A conjugator takes curves with a finite orbit to curves with a finite orbit. -/
theorem HasFiniteOrbit.conj (h : T.HasFiniteOrbit f γ) (hf : IsLift T T f) (hψ : Conjugates T T' ψ f f') :
    T'.HasFiniteOrbit f' (ψ * γ * ψ⁻¹) :=
  ⟨h.1.conj hψ.isLift,
    h.2.imp fun n h => ⟨h.1, (h.2.conj hψ.isLift).trans (.symm ⟨_, (hψ.pow hf n).mem, by simp [mul_assoc]⟩)⟩⟩

theorem HasFiniteOrbit.of_sameCurve (h : T.HasFiniteOrbit f γ) (hf : IsLift T T f) (same : T.SameCurve γ β) :
    T.HasFiniteOrbit f β :=
  let ⟨_, hδ, eq⟩ := same
  eq ▸ h.conj hf ((Conjugates.refl T f).deck_mul hf hδ)

theorem hasFiniteOrbit_pow (hf : IsLift T T f) (hn : 0 < n) : T.HasFiniteOrbit (f ^ n) γ ↔ T.HasFiniteOrbit f γ :=
  and_congr_right' ⟨fun ⟨k, pos, same⟩ => ⟨n * k, Nat.mul_pos hn pos, by rwa [pow_mul]⟩,
    fun ⟨k, pos, same⟩ => ⟨k, pos, pow_mul' f k n ▸ same.pow_mul hf n⟩⟩

theorem IsPeriodic.hasFiniteOrbit (h : T.IsPeriodic f) (hγ : T.IsCurve γ) : T.HasFiniteOrbit f γ :=
  ⟨hγ, h.imp fun _ h => ⟨h.1, _, h.2, rfl⟩⟩

theorem IsPseudoAnosov.conj (h : T.IsPseudoAnosov f) (hf : IsLift T T f) (hψ : Conjugates T T' ψ f f') :
    T'.IsPseudoAnosov f' :=
  ⟨mt (hψ.isPeriodic_iff hf).1 h.1, fun _ finite => h.2 _ (finite.conj (hψ.isLift_right hf) hψ.symm)⟩

/-- A class is pseudo-Anosov if and only if a positive power of it is. -/
theorem isPseudoAnosov_pow (hf : IsLift T T f) (hn : 0 < n) : T.IsPseudoAnosov (f ^ n) ↔ T.IsPseudoAnosov f := by
  refine and_congr (not_congr ⟨?_, ?_⟩) (by simp only [hasFiniteOrbit_pow hf hn])
  exacts [fun ⟨k, pos, mem⟩ => ⟨n * k, Nat.mul_pos hn pos, by rwa [pow_mul]⟩,
    fun ⟨k, pos, mem⟩ => ⟨k, pos, pow_right_comm f k n ▸ pow_mem mem n⟩]

/-- A chord crosses only finitely many lifts of the curves in a finite orbit. -/
theorem HasFiniteOrbit.finite_separates (h : T.HasFiniteOrbit f γ) (hf : IsLift T T f) (x y : Cusp) :
    {β | (∃ n : ℕ, T.SameCurve (f ^ n * γ * (f ^ n)⁻¹) β) ∧ Separates β x y}.Finite := by
  obtain ⟨curve, q, pos, returns⟩ := h
  refine ((Finset.range q).finite_toSet.biUnion fun r _ =>
    T.finite_separates (curve.conj (hf.pow r)).mem (curve.conj (hf.pow r)).isHyperbolic x y).subset ?_
  rintro β ⟨⟨n, same⟩, separates⟩
  refine Set.mem_biUnion (Finset.mem_range.2 (n.mod_lt pos)) ⟨.trans ?_ same, separates⟩
  rw [show f ^ n = f ^ (n % q) * f ^ (q * (n / q)) by rw [← pow_add, Nat.mod_add_div]]
  simpa [mul_assoc] using (returns.pow_mul hf (n / q)).conj (hf.pow (n % q))

/-! ## A curve that crosses none of its images -/

private theorem IsCurve.isCurveSystem_images (h : T.IsCurve γ) (hf : IsLift T T f) {S : Set ℕ}
    (apart : ∀ j ∈ S, ∀ n ≤ j, ∀ β, T.SameCurve (f ^ n * γ * (f ^ n)⁻¹) β → ¬ Crosses γ β) :
    T.IsCurveSystem (T.saturate ((fun n : ℕ => f ^ n * γ * (f ^ n)⁻¹) '' S)) := by
  refine isCurveSystem_saturate (Set.forall_mem_image.2 fun n _ => h.conj (hf.pow n)) ?_
  rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ δ hδ crosses
  wlog le : i ≤ j generalizing i j δ
  · exact this j hj i hi _ (inv_mem hδ)
      (by simpa [mul_assoc] using (crosses_conj (preservesOrder_of_mem hδ).inv).2 crosses.symm) (by omega)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le le
  exact apart _ hj n (by omega) _ ⟨_, (hf.pow i).inv_conj_mem hδ, rfl⟩
    (by simpa [pow_add, mul_assoc] using (crosses_conj (hf.pow i).inv.preservesOrder).2 crosses)

/-- The images of a curve that crosses none of them form an invariant curve system. -/
theorem IsCurve.isCurveSystem_curveOrbit (h : T.IsCurve γ) (hf : IsLift T T f)
    (apart : ∀ n : ℕ, ∀ β, T.SameCurve (f ^ n * γ * (f ^ n)⁻¹) β → ¬ Crosses γ β) :
    T.IsCurveSystem (T.curveOrbit f γ) ∧ Preserves f (T.curveOrbit f γ) := by
  have system := h.isCurveSystem_images hf (S := .univ) fun _ _ n _ => apart n
  rw [Set.image_univ] at system
  refine ⟨system, system.preserves_of_mapsTo hf ?_⟩
  rintro β ⟨_, ⟨n, rfl⟩, same⟩
  exact ⟨_, ⟨n + 1, rfl⟩, by simpa [pow_succ', mul_assoc] using same.imp (·.conj hf) (·.conj hf)⟩

/-- A curve that crosses none of its first `size` images is one of them. -/
theorem IsCurve.hasFiniteOrbit (h : T.IsCurve γ) (hf : IsLift T T f)
    (apart : ∀ n ≤ T.size, ∀ β, T.SameCurve (f ^ n * γ * (f ^ n)⁻¹) β → ¬ Crosses γ β) :
    ∃ n, 0 < n ∧ n ≤ T.size ∧ T.SameCurve γ (f ^ n * γ * (f ^ n)⁻¹) := by
  have system := h.isCurveSystem_images hf (S := {j | j ≤ T.size}) fun _ hj n le => apart n (le.trans hj)
  obtain ⟨i, j, lt, le, same⟩ := system.exists_sameCurve _ fun n le => subset_saturate ⟨n, le, rfl⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le lt.le
  exact ⟨n, by omega, by omega, by simpa [pow_add, mul_assoc] using same.conj (hf.pow i).inv⟩

/-! ## Arcs with a finite orbit -/

/-- A lift that fixes the beginning of a simple arc fixes its end exactly when it keeps a certain path beside it. -/
private theorem IsArc.exists_witness (arc : T.IsArc (x, y)) :
    ∃ γ, T.RunsBeside γ x ∧ ∀ g, IsLift T T g → g x = x → (g y = y ↔ g * γ * g⁻¹ = γ) := by
  by_cases! same : ∃ δ ∈ T.deck, δ x = y
  · obtain ⟨δ, hδ, rfl⟩ := same
    obtain ⟨γ, beside, eq⟩ := arc.exists_runsBeside hδ
    refine ⟨γ, beside, fun g hg fixed => ?_⟩
    rw [← eq, show g (γ x) = (g * γ * g⁻¹) x by rw [Perm.mul_apply, Perm.inv_eq_iff_eq.2 fixed.symm]; rfl]
    exact ⟨RunsBeside.unique (by simpa only [fixed] using beside.conj hg) beside, fun eq => by rw [eq]⟩
  · exact ⟨_, arc.runsBeside_loop same, fun g hg _ => by
      rw [← conj_inv, ← hg.loop_apply, inv_inj, T.loop_injective.eq_iff]⟩

/-- If all curves have finite orbits, then so has every simple arc from a puncture to itself. Fix an edge at the
puncture of an image of the arc. The image is that edge, or has a path beside it that crosses the edge or goes around
its far end. That leaves finitely many possibilities. -/
private theorem RunsBeside.exists_sameArc (beside : T.RunsBeside γ x) (hf : IsLift T T f)
    (all : ∀ γ, T.IsCurve γ → T.HasFiniteOrbit f γ) : ∃ n : ℕ, 0 < n ∧ T.SameArc (x, γ x) (f ^ n • (x, γ x)) := by
  -- These are the places where an image that begins at `u` can end, up to turns about `u`, if `uv` is an edge.
  let ends (β : Perm Cusp) (u v : Cusp) : Set Cusp := insert v <| insert (T.loop v u) <| (·⁻¹ u) ''
    {α : Perm Cusp | T.IsCurve β ∧ (∃ n : ℕ, T.SameCurve (f ^ n * β * (f ^ n)⁻¹) α) ∧ Separates α u v}
  have few (β u v) : (ends β u v).Finite := .insert _ <| .insert _ <| .image _ <| by
    by_cases curve : T.IsCurve β
    exacts [((all β curve).finite_separates hf u v).subset fun _ => And.right, by simp [curve]]
  let S : Set (Perm Cusp × Chord) := ⋃ β ∈ ({γ, γ⁻¹ * T.loop x} : Set _), ⋃ e,
    (fun w => (β, (T.liftEdge e).1, w)) '' ends β (T.liftEdge e).1 (T.liftEdge e).2
  have finite : S.Finite := (Set.toFinite _).biUnion fun β _ => Set.finite_iUnion fun e => (few ..).image _
  -- Every image of the arc, in one of its two directions, has a lift in the finite set `S`.
  have image (n : ℕ) : ∃ s ∈ S, (s.1 = γ ∨ s.1 = γ⁻¹ * T.loop x) ∧ T.SameArc (f ^ n • (x, s.1⁻¹ x)) s.2 := by
    obtain ⟨z, edge⟩ := exists_farey ((f ^ n) x)
    have arc : T.IsArc (x, (f ^ n)⁻¹ z) := by
      simpa [smul_chord] using (T.isArc_of_farey (a := (_, _)) edge).map (hf.pow n).inv
    obtain ⟨δ, hδ, fixed, β, which, position⟩ := beside.exists_of_isArc arc
    obtain ⟨ε, hε, hu, hv⟩ := (T.over_under edge).exists_deck (T.over_liftEdge _)
    generalize T.under ((f ^ n) x) z = e at hu hv
    obtain ⟨ε, hε, hu, hv⟩ : ∃ ε ∈ T.deck,
        (ε * f ^ n) x = (T.liftEdge e).1 ∧ (ε * f ^ n) (δ ((f ^ n)⁻¹ z)) = (T.liftEdge e).2 :=
      ⟨_, mul_mem hε ((hf.pow n).conj_mem (inv_mem hδ)), by rw [← fixed]; simpa using hu, by simpa using hv⟩
    have lift := (hf.pow n).deck_mul hε
    refine ⟨(β, _, (ε * f ^ n) (β⁻¹ x)), Set.mem_biUnion which (Set.mem_iUnion.2 ⟨e, _, ?_, rfl⟩),
      which, ε, hε, hu, rfl⟩
    rw [← hu, ← hv]
    generalize δ ((f ^ n)⁻¹ z) = w at position
    refine position.imp (fun eq => by rw [eq]) fun right => ?_
    have runs : T.RunsBeside β x := which.elim (· ▸ beside) (· ▸ beside.other)
    by_cases! free : ∀ p, β p ≠ p
    · exact .inr ⟨ε * f ^ n * β * (ε * f ^ n)⁻¹, ⟨runs.isCurve free, ⟨n, ε, hε, by simp [mul_assoc]⟩,
        (separates_conj lift.preservesOrder).2 fun same => right (same.1 runs.mem_leftOf)⟩, by simp⟩
    · obtain ⟨p, fixed⟩ := free
      obtain rfl := runs.eq_loop_inv fixed
      obtain rfl : w = p := not_not.1 (mt T.mem_leftOf_loop_inv right)
      exact .inl (by rw [lift.loop_apply]; simp)
  -- So two of the images are the same.
  choose s mem which same using image
  obtain ⟨i, j, lt, eq⟩ := finite.exists_lt_map_eq_of_forall_mem mem
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le lt.le
  have returns := (same i).trans (eq ▸ same (i + n)).symm
  rw [pow_add, mul_smul, sameArc_smul_iff (hf.pow i)] at returns
  refine ⟨n, by omega, ?_⟩
  obtain eq | eq := which i <;> rw [eq] at returns
  · have back : T.SameArc (γ⁻¹ x, x) (x, γ x) := ⟨γ, beside.mem, by simp, rfl⟩
    exact (back.symm.trans returns.swap).trans (back.map (hf.pow n))
  · have back : T.SameArc (x, (γ⁻¹ * T.loop x)⁻¹ x) (x, γ x) := ⟨_, T.loop_mem x, T.loop_apply_self x, by simp⟩
    exact (back.symm.trans returns).trans (back.map (hf.pow n))

/-- A class under which every curve has a finite orbit is periodic. In particular, so is every class of a pair of pants,
which has no curves. -/
theorem isPeriodic_of_forall_hasFiniteOrbit (hf : IsLift T T f) (h : ∀ γ, T.IsCurve γ → T.HasFiniteOrbit f γ) :
    T.IsPeriodic f := by
  have returns (a : Chord) (arc : T.IsArc a) : ∃ n : ℕ, 0 < n ∧ ∀ k, T.SameArc a (f ^ (n * k) • a) := by
    obtain ⟨γ, beside, witness⟩ := IsArc.exists_witness arc
    obtain ⟨n, pos, same⟩ := beside.exists_sameArc hf h
    obtain ⟨δ, hδ, (first : (δ * f ^ n) a.1 = a.1), (last : (δ * f ^ n) (γ a.1) = γ a.1)⟩ := same.symm
    have lift := (hf.pow n).deck_mul hδ
    have once : T.SameArc (f ^ n • a) a := ⟨δ, hδ, first, (witness _ lift first).2 <|
      (beside.conj lift).unique (by rwa [first]) (.trans (by simp) (last.trans (congrArg γ first.symm)))⟩
    exact ⟨n, pos, Nat.rec (.refl a) fun k ih => by
      simpa only [Nat.mul_succ, pow_add, mul_smul] using ih.trans (once.symm.map (hf.pow (n * k)))⟩
  choose n pos same using fun e => returns _ (isArc_of_farey (T.over_liftEdge e).farey)
  refine ⟨∏ e, n e, Finset.prod_pos fun e _ => pos e, (hf.pow _).mem_deck_of_forall_over fun e => ?_⟩
  obtain ⟨k, eq⟩ := Finset.dvd_prod_of_mem n (Finset.mem_univ e)
  obtain ⟨δ, hδ, first, last⟩ := eq ▸ same e k
  exact ⟨_, _, T.over_liftEdge e, by simpa only [first, last, smul_chord] using (T.over_liftEdge e).map hδ⟩

/-- A lift that fixes a simple arc and keeps no curve is the identity. The paths beside the arc are then peripheral, so
all simple arcs that begin where it does are fixed too. -/
theorem IsArc.eq_one_of_fixes (arc : T.IsArc a) (hf : IsLift T T f) (first : f a.1 = a.1) (last : f a.2 = a.2)
    (none : ∀ γ, T.IsCurve γ → f * γ * f⁻¹ ≠ γ) : f = 1 := by
  have step {x y z} (arc : T.IsArc (x, y)) (first : f x = x) (last : f y = y) (arc' : T.IsArc (x, z)) : f z = z := by
    obtain ⟨γ, beside, witness⟩ := arc.exists_witness
    have path : Commute f γ := mul_inv_eq_iff_eq_mul.1 ((witness f hf first).1 last)
    have loop : Commute f (T.loop x) := mul_inv_eq_iff_eq_mul.1 (by rw [← hf.loop_apply, first])
    obtain ⟨δ, hδ, fixed, β, which, position⟩ := beside.exists_of_isArc arc'
    obtain ⟨k, rfl⟩ := exists_eq_zpow_loop hδ fixed
    obtain ⟨runs, keeps⟩ : T.RunsBeside β x ∧ Commute f β :=
      which.elim (· ▸ ⟨beside, path⟩) (· ▸ ⟨beside.other, path.inv_right.mul_right loop⟩)
    refine (T.loop x ^ k).injective ?_
    rw [← Perm.mul_apply, ← (loop.zpow_right k).eq, Perm.mul_apply]
    obtain eq | right := position
    · rw [eq, ← Perm.mul_apply, keeps.inv_right.eq, Perm.mul_apply, first]
    have conj := mul_inv_eq_iff_eq_mul.2 keeps.eq
    obtain ⟨p, fixed⟩ : ∃ p, β p = p := by_contra fun free => none β (runs.isCurve (not_exists.1 free)) conj
    obtain rfl := runs.eq_loop_inv fixed
    rw [← conj_inv, ← hf.loop_apply, inv_inj, T.loop_injective.eq_iff] at conj
    rwa [not_not.1 (mt T.mem_leftOf_loop_inv right)]
  suffices ∀ x, f x = x ∧ ∃ y, T.IsArc (x, y) ∧ f y = y from Equiv.ext fun x => (this x).1
  intro x
  induction farey_connected a.1 x with
  | refl => exact ⟨first, _, arc, last⟩
  | @tail x z _ edge ih =>
    obtain ⟨first, y, arc, last⟩ := ih
    exact ⟨step arc first last (isArc_of_farey edge), x, isArc_of_farey edge.symm, first⟩

/-- Under a pseudo-Anosov class no simple arc has a finite orbit. -/
theorem IsPseudoAnosov.not_sameArc (h : T.IsPseudoAnosov f) (hf : IsLift T T f) (ha : T.IsArc a) (hn : 0 < n) :
    ¬ T.SameArc a ((f ^ n) a.1, (f ^ n) a.2) := fun same => by
  obtain ⟨δ, hδ, first, last⟩ := same.symm
  have trivial := ha.eq_one_of_fixes ((hf.pow n).deck_mul hδ) first last fun γ curve eq =>
    h.2 γ ⟨curve, n, hn, .symm ⟨δ, hδ, by simpa [mul_assoc] using eq⟩⟩
  exact h.1 ⟨n, hn, inv_eq_of_mul_eq_one_right trivial ▸ inv_mem hδ⟩

end Triangulation

end MappingClasses
