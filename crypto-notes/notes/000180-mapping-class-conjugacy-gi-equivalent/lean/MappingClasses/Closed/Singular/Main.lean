import MappingClasses.Closed.Singular.Search
import MappingClasses.Closed.Singular.Reducible
import MappingClasses.Closed.Singular.Thurston.Main
import MappingClasses.Closed.Pieces.FindCanonical
import MappingClasses.Closed.Words.Rooms

/-!
# Where to puncture a closed surface (Sections 8.2 and 8.3)

Every class of infinite order has a small power with a principal lift. For a reducible class, that lift keeps the
puncture on a reducing curve (`Reducible`). For a pseudo-Anosov class, it keeps the puncture at a singular point
(`Thurston`). So the one search for principal lifts serves both cases, which the paper treats separately. We hand every
listed lift to the algorithms for punctured surfaces, and test on the closed surface the curves or the conjugators that
they return.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv Singular Triangulation

/-! ## On an invariant curve -/

/-- The curves that may have a finite orbit: the one about which we have spun, and reducing curves of the listed lifts
of the small powers of `f`. -/
def Singular.suspects (T : Triangulation) (f : Lift) : List Lift :=
  toLift (T.along baseEdge.swap) :: (List.range (T.size * Leaf.iterations T.size)).flatMap fun k =>
    (candidates T (T.power f (k + 1))).flatMap fun φ => canFind_reducing.run (T, φ)

section

variable {T : Triangulation} [T.IsClosed] {f γ φ : Lift} {k : ℕ} (hf : IsLift T T f.1)
  (infinite : ¬ T.ClosedPeriodic f.1)

private theorem along_eq : (toLift (T.along baseEdge.swap)).1 = T.beside baseEdge := by
  have arc : T.IsArc baseEdge := isArc_of_farey farey_baseEdge
  rw [arc.swap.along_eq]
  exact coe_toLift (deck_le_lifts arc.isCurve_beside.mem)

include hf

theorem Singular.isClosedPower_of_mem (h : φ ∈ candidates T (f ^ (k + 1))) : T.IsClosedPower φ.1 f.1 :=
  ⟨(isLift_of_mem_candidates hf h).1, k + 1, k.succ_pos, (isLift_of_mem_candidates hf h).2⟩

include infinite

theorem Singular.isCurve_of_mem_suspects (h : γ ∈ suspects T f) : T.IsCurve γ.1 := by
  simp only [suspects, List.mem_cons, List.mem_flatMap, hf.power_eq] at h
  obtain rfl | ⟨k, -, φ, listed, mem⟩ := h
  · exact along_eq (T := T) ▸ (isArc_of_farey farey_baseEdge).isCurve_beside
  · have power := isClosedPower_of_mem hf listed
    exact (canFind_reducing.spec (T, φ) ⟨power.isLift, power.not_isPeriodic hf infinite⟩).1.isCurve _ (mem_curves mem)

/-- If some curve has a finite orbit, then so has one of the suspects. -/
theorem Singular.exists_mem_suspects {x : T.Circle} (finite : T.ClosedFiniteOrbit f.1 x) :
    ∃ γ ∈ suspects T f, T.ClosedFiniteOrbit f.1 (T.axis γ.1) := by
  by_cases lucky : T.ClosedFiniteOrbit f.1 (T.point baseEdge)
  · exact ⟨_, List.mem_cons_self,
      along_eq (T := T) ▸ lucky.of_sameCurve hf (isArc_of_farey farey_baseEdge).sameCurve_axis_beside⟩
  -- A canonical curve has a small period, so a principal lift of a small power fixes one of its walls.
  obtain ⟨x, canonical⟩ := closedCrs_nonempty hf infinite finite
  obtain ⟨n, pos, le, same⟩ := exists_period_of_mem_closedCrs hf canonical
  obtain ⟨p, hp, fixed⟩ := same.symm
  have hg := pow_mem (act_mem_mod hf) n
  obtain ⟨m, pos', le', t, principal⟩ := exists_principal_of_fixes (mul_mem (pi_le_mod hp) hg) fixed.symm
  have fixes : (x.push ^ t * (p * T.act f.1 ^ n) ^ m) x = x := by
    rw [Perm.mul_apply, Perm.pow_apply_eq_self_of_apply_eq_self (f := p * T.act f.1 ^ n) fixed.symm,
      Circle.zpow_push_apply_self]
  obtain ⟨q, hq, eq⟩ := exists_pi_mul_pow hg hp m
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos pos pos').ne'
  rw [eq, ← pow_mul, hk, ← mul_assoc] at principal fixes
  -- The listed conjugate of this lift fixes an arc, so it is reducible on the punctured surface.
  obtain ⟨φ, listed, r, -, eq⟩ :=
    exists_mem_candidates hf lucky k.succ_pos (mul_mem (zpow_mem x.push_mem_pi t) hq) principal
  have power := isClosedPower_of_mem hf listed
  obtain ⟨system, invariant, found⟩ := canFind_reducing.spec (T, φ) ⟨power.isLift, power.not_isPeriodic hf infinite⟩
  obtain ⟨γ, mem⟩ := List.exists_mem_of_ne_nil _ fun nil => (found nil).not_sameArc power.isLift (r x).isArc Nat.one_pos
    ((r x).isArc.sameArc_of_act_eq power.isLift (by
      rw [point_chord, eq, Perm.mul_apply, Perm.inv_eq_iff_eq.2 rfl, Perm.mul_apply, fixes])).symm
  refine ⟨γ, ?_, (power.closedFiniteOrbit_iff hf).1
    ((system.hasFiniteOrbit power.isLift invariant (mem_curves mem)).closedFiniteOrbit power.isLift)⟩
  simp only [suspects, List.mem_cons, List.mem_flatMap, hf.power_eq, List.mem_range]
  exact .inr ⟨k, Nat.lt_of_succ_le (hk ▸ Nat.mul_le_mul le le'), φ, listed, mem⟩

end

/-- **Theorem 4.1(a),** the main step. For a class of infinite order one can find a curve with a finite orbit, unless
the class is pseudo-Anosov. -/
theorem canFind_closedReducing :
    CanFind (fun ((T, f) : Triangulation × Lift) => T.IsClosed ∧ IsLift T T f.1 ∧ ¬ T.ClosedPeriodic f.1)
      fun (T, f) (o : Option Lift) => (∀ γ ∈ o, T.ClosedReduces f.1 γ.1) ∧ (o = none → T.ClosedPseudoAnosov f.1) := by
  refine ⟨fun (T, f) => (suspects T f).find? fun γ => canFind_closedFiniteOrbit.run (T, f, γ), by polytime,
    fun (T, f) ⟨closed, hf, infinite⟩ => ?_⟩
  have test (γ) (mem : γ ∈ suspects T f) :=
    canFind_closedFiniteOrbit.spec (T, f, γ) ⟨closed, hf, infinite, isCurve_of_mem_suspects hf infinite mem⟩
  refine ⟨fun γ found => ?_, fun none => ⟨infinite, fun x finite => ?_⟩⟩
  · have mem := List.mem_of_find?_eq_some found
    exact ⟨closed, hf, infinite, isCurve_of_mem_suspects hf infinite mem, (test γ mem).1 (List.find?_some found :)⟩
  · obtain ⟨γ, mem, finite⟩ := exists_mem_suspects hf infinite finite
    exact List.find?_eq_none.1 none γ mem ((test γ mem).2 finite)

/-! ## At a singular point -/

/-- The conjugators, on the punctured surfaces, between the listed lifts `φ` and `φ'` of equal small powers of `f` and
`f'`, up to powers of `φ`. -/
def Singular.liftConjugators (T T' : Triangulation) (f f' : Lift) : List Lift :=
  (List.range T.size).flatMap fun k => (candidates T (T.power f (k + 1))).flatMap fun φ =>
    (candidates T' (T'.power f' (k + 1))).flatMap fun φ' => canFind_conjugators.run (T, φ, T', φ')

section

variable {T T' : Triangulation} [T.IsClosed] {f f' : Lift} {ψ : Perm Cusp} (hf : IsLift T T f.1)
  (hf' : IsLift T' T' f'.1) (pA : T.ClosedPseudoAnosov f.1) (h : ClosedConjugates T T' ψ f.1 f'.1)
include hf hf' pA h

/-- A conjugator takes principal lifts to principal lifts. So, followed by a push `P`, it conjugates two listed lifts on
the punctured surfaces. -/
theorem Singular.exists_conjugates_candidates : ∃ k < T.size, ∃ φ ∈ candidates T (f ^ (k + 1)),
    ∃ φ' ∈ candidates T' (f' ^ (k + 1)), ∃ P, IsLift T' T' P ∧ T'.act P ∈ T'.pi ∧ Conjugates T T' (P * ψ) φ.1 φ'.1 := by
  have hψ := h.isLift
  have := hψ.isClosed
  obtain ⟨_ | k, pos, le, p, hp, principal⟩ := exists_principal_of_pseudoAnosov hf pA
  · omega
  obtain ⟨φ, listed, q, hq, eq⟩ := exists_mem_candidates hf (pA.2 _) pos hp principal
  replace principal : IsPrincipal (T.act φ.1) :=
    principal.map q (preservesOrder_of_mem_mod (pi_le_mod hq)) fun x => by simp [eq]
  obtain ⟨hφ, p, hp, lies⟩ := isLift_of_mem_candidates hf listed
  obtain ⟨p', hp', lies'⟩ := h.exists_act_eq hf hf' hφ hp lies
  obtain ⟨φ', listed', q', hq', eq'⟩ := exists_mem_candidates hf' (h.not_closedFiniteOrbit hf hf' pA _) pos hp'
    (lies' ▸ principal.map hψ.circle hψ.preservesOrder_circle (hψ.circle_act hφ))
  obtain ⟨P, hP, -, rfl⟩ := mem_mod_iff.1 (pi_le_mod hq')
  have hφ' := (isLift_of_mem_candidates hf' listed').1
  have image := (hψ.mul hφ).mul hψ.inv
  rw [← lies', ← act_inv hP, ← act_mul hP image, ← act_mul (hP.mul image) hP.inv, eq_comm,
    act_eq_act_iff ((hP.mul image).mul hP.inv) hφ'] at eq'
  exact ⟨k, le, φ, listed, φ', listed', P, hP, hq', hP.mul hψ, by simpa [mul_assoc] using eq'⟩

/-- On the closed surface, every conjugator is the product of a listed class and a power of `f`. -/
theorem Singular.exists_mem_liftConjugators :
    ∃ χ ∈ liftConjugators T T' f f', IsLift T T' χ.1 ∧ ∃ t : ℤ, ∃ p ∈ T.pi, T.act (χ.1⁻¹ * ψ) = p * T.act f.1 ^ t := by
  have hψ := h.isLift
  have := hψ.isClosed
  obtain ⟨k, le, φ, listed, φ', listed', P, hP, pushes, conj⟩ := exists_conjugates_candidates hf hf' pA h
  obtain ⟨hφ, p, hp, lies⟩ := isLift_of_mem_candidates hf listed
  have hφ' := (isLift_of_mem_candidates hf' listed').1
  obtain ⟨sound, complete⟩ :=
    canFind_conjugators.spec (T, φ, T', φ') ⟨hφ, hφ', (isClosedPower_of_mem hf listed).isPseudoAnosov hf pA⟩
  obtain ⟨χ, mem, t, same⟩ := complete (P * ψ) conj
  have hχ := (sound χ mem).isLift
  refine ⟨χ, ?_, hχ, ?_⟩
  · simp only [liftConjugators, List.mem_flatMap, hf.power_eq, hf'.power_eq, List.mem_range]
    exact ⟨k, le, φ, listed, φ', listed', mem⟩
  -- On the punctured surface `P * ψ` is `χ * φ ^ t`. Now fill the puncture in.
  have push := (hχ.inv.mul hP).mul hχ.inv.inv
  have product : T.act (χ.1⁻¹ * P * χ.1⁻¹⁻¹) * T.act (χ.1⁻¹ * ψ) = T.act φ.1 ^ t := by
    rw [← act_mul push (hχ.inv.mul hψ), ← act_zpow hφ, act_eq_act_iff (push.mul (hχ.inv.mul hψ)) (hφ.zpow t)]
    simpa [mul_assoc] using hχ.inv.conj_mem same
  obtain ⟨r, hr, s, power⟩ : T.act φ.1 ^ t ∈ liftsOfPowers hf :=
    (liftsOfPowers hf).zpow_mem ⟨p, hp, (k + 1 : ℕ), lies⟩ t
  exact ⟨s, _, mul_mem (inv_mem (hχ.inv.act_conj_mem_pi hP pushes)) hr, by
    rw [mul_assoc _ r, ← power, ← product, inv_mul_cancel_left]⟩

end

open Classical in
/-- **Theorem 4.1(b).** On closed surfaces too, the conjugators from a pseudo-Anosov class `f` to a class `f'` can be
listed, up to powers of `f`. -/
theorem canFind_closedConjugators : CanFind
    (fun ((T, f, T', f') : Triangulation × Lift × Triangulation × Lift) =>
      T.IsClosed ∧ IsLift T T f.1 ∧ IsLift T' T' f'.1 ∧ T.ClosedPseudoAnosov f.1)
    fun (T, f, T', f') (L : List Lift) => (∀ φ ∈ L, ClosedConjugates T T' φ.1 f.1 f'.1) ∧
      ∀ ψ, ClosedConjugates T T' ψ f.1 f'.1 → ∃ φ ∈ L, ∃ t : ℤ, T'.act (ψ * (φ.1 * f.1 ^ t)⁻¹) ∈ T'.pi := by
  refine ⟨fun (T, f, T', f') => (liftConjugators T T' f f').filter fun χ =>
    IsLift T T' χ.1 ∧ canFind_mem_pi.run (T', χ * f * χ⁻¹ * f'⁻¹), by polytime,
    fun (T, f, T', f') ⟨_, hf, hf', pA⟩ => ?_⟩
  have test {χ : Lift} (hχ : IsLift T T' χ.1) :=
    canFind_mem_pi.spec (T', χ * f * χ⁻¹ * f'⁻¹) ⟨hχ.isClosed, ((hχ.mul hf).mul hχ.inv).mul hf'.inv⟩
  simp only [List.mem_filter, decide_eq_true_eq]
  refine ⟨fun χ h => ⟨h.2.1, (test h.2.1).1 h.2.2⟩, fun ψ h => ?_⟩
  obtain ⟨χ, mem, hχ, t, p, hp, eq⟩ := exists_mem_liftConjugators hf hf' pA h
  have hg := hχ.inv.mul h.isLift
  have isotopic : T'.act (ψ * (χ.1 * f.1 ^ t)⁻¹) ∈ T'.pi := by
    simpa [mul_assoc] using hχ.act_conj_mem_pi (hg.mul (hf.zpow t).inv)
      (by rwa [act_mul hg (hf.zpow t).inv, act_inv (hf.zpow t), act_zpow hf, eq, mul_inv_cancel_right])
  exact ⟨χ, ⟨mem, hχ, (test hχ).2 (h.of_mul_zpow hf hf' hχ isotopic).mem⟩, t, isotopic⟩

end MappingClasses
