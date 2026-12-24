import MappingClasses.Closed.Pushing.Curves

/-!
# The definitions, on the circle of simple arcs

`Definitions` describes a closed surface through its fundamental group. Here we restate each of those notions in terms
of the action on the circle, which is the form that the proofs use.
-/

noncomputable section

namespace MappingClasses

open Equiv

open Triangulation

/-- Having a finite orbit depends only on the curve. -/
theorem Triangulation.ClosedFiniteOrbit.of_mem_walls {T : Triangulation} [T.IsClosed] {f : Perm Cusp} {x y : T.Circle}
    (h : T.ClosedFiniteOrbit f x) (hf : IsLift T T f) (hy : y ∈ x.walls) : T.ClosedFiniteOrbit f y := by
  obtain ⟨⟨n, pos, p, hp, eq⟩, q, hq, hy⟩ := And.intro h hy
  have mod := pow_mem (act_mem_mod hf) n
  have eq' := congrArg Circle.rev eq
  rw [Circle.rev_apply mod, Circle.rev_apply (pi_le_mod hp)] at eq'
  refine ⟨n, pos, _, mul_mem (mul_mem (conj_mem_pi mod hq) hp) (inv_mem hq), ?_⟩
  rcases hy with rfl | rfl <;> simp [← eq, ← eq']

namespace Surface

variable {S : Surface} {γ δ φ ψ : Perm Cusp}

theorem isClosed (h : S.closed = true) : S.T.IsClosed := ⟨(S.of_closed h).1, (S.of_closed h).2⟩

theorem contractible_eq (h : S.closed = true) : S.contractible = S.T.contractible := by
  simp only [contractible, h, true_and, Triangulation.contractible]

/-- The classes that are isotopic to the identity on the closed surface are the pushes. -/
theorem isotopic_iff_act_mem (h : S.closed = true) (lift : IsLift S.T S.T (φ * ψ⁻¹)) :
    S.Isotopic φ ψ ↔ S.T.act (φ * ψ⁻¹) ∈ S.T.pi := by
  have := isClosed h
  rw [Isotopic, contractible_eq h, mem_pi_iff]
  generalize φ * ψ⁻¹ = φ at lift
  constructor <;> rintro ⟨δ, hδ, inner⟩
  · obtain ⟨ε, hε, top⟩ := S.T.exists_deck_apply (φ ⊤) ⊤
    have push : S.T.IsPush (ε * δ) (ε * φ) := ⟨lift.deck_mul hε, top, fun γ hγ => by
      simpa [mul_assoc] using (IsLift.of_mem hε).conj_mem_contractible (inner γ hγ)⟩
    exact ⟨_, mul_mem hε hδ, (push.act_eq (mul_mem hε hδ)).symm.trans (act_deck_mul hε lift)⟩
  · have push := isPush_pushLift hδ
    have hε := (act_eq_act_iff lift push.isLift).1 inner.symm
    exact ⟨_, mul_mem hε hδ, fun γ hγ =>
      by simpa [mul_assoc] using (IsLift.of_mem hε).conj_mem_contractible (push.conj γ hγ)⟩

/-- Two curves are homotopic on the closed surface exactly if a push takes one wall to the other. -/
theorem homotopic_iff_axis (h : S.closed = true) (hγ : S.T.IsCurve γ) (hδ : S.T.IsCurve δ) :
    S.Homotopic γ δ ↔ ∃ p ∈ S.T.pi, S.T.axis δ = p (S.T.axis γ) := by
  have := isClosed h
  have iff {ε} (hε : ε ∈ S.T.deck) : δ * (ε * γ * ε⁻¹)⁻¹ ∈ S.contractible ↔ S.T.axis δ = S.T.push ε (S.T.axis γ) := by
    rw [← hγ.axis_deck_conj hε, hδ.axis_eq_axis_iff (hγ.conj (.of_mem hε)), contractible_eq h]
  refine ⟨fun ⟨ε, hε, mem⟩ => ⟨_, push_mem_pi hε, (iff hε).1 mem⟩, fun ⟨p, hp, eq⟩ => ?_⟩
  obtain ⟨ε, hε, rfl⟩ := mem_pi_iff.1 hp
  exact ⟨ε, hε, (iff hε).2 eq⟩

/-- Two curves can be made disjoint on the closed surface exactly if their walls do not cross. -/
theorem canBeDisjoint_iff_axis (h : S.closed = true) (hγ : S.T.IsCurve γ) (hδ : S.T.IsCurve δ) :
    S.CanBeDisjoint γ δ ↔ ∀ y ∈ (S.T.axis δ).walls, ¬ (S.T.axis γ).Transverse y := by
  have := isClosed h
  constructor
  · rintro ⟨R, hR, γ', hγ', δ', hδ', first, second⟩ y hy crosses
    obtain ⟨p, hp, eq⟩ := (homotopic_iff_axis h hγ (hR.isCurve _ hγ')).1 first
    obtain ⟨q, hq, eq'⟩ := (homotopic_iff_axis h hδ (hR.isCurve _ hδ')).1 second
    obtain ⟨β, hβ, wall⟩ := (hR.isCurve _ hδ').mem_walls_axis.1
      ((Circle.walls_eq ⟨q, hq, .inl eq'⟩).symm ▸ Circle.apply_mem_walls hp hy)
    exact hR.not_transverse hγ' (hR.saturate_subset (Set.singleton_subset_iff.2 hδ') hβ)
      (by rwa [eq, wall, Circle.transverse_apply_iff (pi_le_mod hp)])
  · intro apart
    obtain ⟨a, ha, beside⟩ := hδ.exists_beside
    have mem : δ ∈ S.T.pushOffs a :=
      ha.mem_pushOffs.2 ⟨a, self_mem_arcs a, beside.imp .symm fun eq => by rw [eq, inv_inv]⟩
    have same : S.T.wall a ∈ (S.T.axis δ).walls :=
      ⟨1, one_mem _, ha.axis_beside ▸ hδ.axis_inv ▸ beside.imp (congrArg _) (congrArg _)⟩
    obtain ⟨β, hβ, avoids, eq⟩ := ha.exists_avoids (by rwa [← walls_wall, Circle.walls_eq same])
    refine ⟨_, hβ.isCurveSystem.union ha.isCurveSystem_pushOffs fun α hα _ => ?_, β, .inl (subset_saturate rfl), δ,
      .inr mem, (homotopic_iff_axis h hγ hβ).2 ⟨1, one_mem _, eq⟩, 1, one_mem _, by simp⟩
    refine Avoids.not_crosses ?_ ha (hβ.isCurveSystem.isHyperbolic hα)
    obtain ⟨_, rfl, same | same⟩ := hα
    exacts [avoids.congr same, (avoids.inv hβ.isHyperbolic).congr same]

end Surface

namespace MappingClass

variable {f f' : MappingClass} {γ φ : Perm Cusp}

/-- A class is periodic if some power of it is a push. -/
theorem isPeriodic_iff_closed (h : f.S.closed = true) : f.IsPeriodic ↔ f.S.T.ClosedPeriodic f.lift :=
  have := f.S.isClosed h
  exists_congr fun n => by rw [f.S.isotopic_iff_act_mem h (f.isLift.pow n), inv_one, mul_one, act_pow f.isLift]

/-- A curve has a finite orbit if some power of the class fixes its wall, up to a push. -/
theorem hasFiniteOrbit_iff_closed (h : f.S.closed = true) :
    f.HasFiniteOrbit γ ↔ f.S.T.IsCurve γ ∧ f.S.T.ClosedFiniteOrbit f.lift (f.S.T.axis γ) := by
  have := f.S.isClosed h
  refine and_congr_right fun hγ => exists_congr fun n => and_congr_right fun _ => ?_
  have mem := push_mem_pi (f.S.T.position_mem ((f.lift ^ n) ⊤))
  rw [f.S.homotopic_iff_axis h hγ (hγ.conj (f.isLift.pow n)), hγ.axis_conj (f.isLift.pow n), filled, act_pow f.isLift]
  exact ⟨fun ⟨p, hp, eq⟩ => ⟨_, mul_mem (inv_mem mem) hp, by simp [← eq]⟩,
    fun ⟨p, hp, eq⟩ => ⟨_, mul_mem mem hp, by simp [eq]⟩⟩

/-- Every wall comes from a curve, so the two notions of a pseudo-Anosov class agree. -/
theorem isPseudoAnosov_iff_closed (h : f.S.closed = true) : f.IsPseudoAnosov ↔ f.S.T.ClosedPseudoAnosov f.lift := by
  have := f.S.isClosed h
  simp only [IsPseudoAnosov, isPeriodic_iff_closed h, hasFiniteOrbit_iff_closed h]
  refine and_congr_right fun _ => ⟨fun none x finite => ?_, fun none γ finite => none _ finite.2⟩
  obtain ⟨γ, hγ, rfl⟩ := x.exists_isCurve
  exact none γ ⟨hγ, finite⟩

/-- A curve is canonical if its wall has a finite orbit and crosses no wall with a finite orbit. -/
theorem mem_crs_iff_closed (h : f.S.closed = true) : γ ∈ f.crs ↔ f.S.T.IsCurve γ ∧
    f.S.T.ClosedFiniteOrbit f.lift (f.S.T.axis γ) ∧
    ∀ y, f.S.T.ClosedFiniteOrbit f.lift y → ¬ (f.S.T.axis γ).Transverse y := by
  have := f.S.isClosed h
  simp only [crs, Set.mem_ofPred_eq, hasFiniteOrbit_iff_closed h, and_assoc]
  refine and_congr_right fun hγ => and_congr_right fun _ => ⟨fun disjoint y finite => ?_, fun apart δ ⟨hδ, finite⟩ =>
    (f.S.canBeDisjoint_iff_axis h hγ hδ).2 fun y hy => apart y (finite.of_mem_walls f.isLift hy)⟩
  obtain ⟨δ, hδ, rfl⟩ := y.exists_isCurve
  exact (f.S.canBeDisjoint_iff_axis h hγ hδ).1 (disjoint δ ⟨hδ, finite⟩) _ (Circle.self_mem_walls _)

/-- A conjugator has to conjugate one class to the other only up to a push. -/
theorem isConjugator_iff_closed (h : f'.S.closed = true) :
    IsConjugator φ f f' ↔ ClosedConjugates f.S.T f'.S.T φ f.lift f'.lift :=
  have iff (hφ : IsLift f.S.T f'.S.T φ) := f'.S.isotopic_iff_act_mem h ((hφ.conj f.isLift).mul f'.isLift.inv)
  ⟨fun ⟨hφ, same⟩ => ⟨hφ, (iff hφ).1 same⟩, fun ⟨hφ, same⟩ => ⟨hφ, (iff hφ).2 same⟩⟩

end MappingClass

end MappingClasses
