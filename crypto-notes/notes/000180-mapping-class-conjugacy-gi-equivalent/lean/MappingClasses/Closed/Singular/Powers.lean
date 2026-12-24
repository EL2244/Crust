import MappingClasses.Closed.Pieces.Action

/-!
# The lifts of the powers of a class

On the circle of a closed surface, the lifts of `f ^ k` are the maps `p * T.act f ^ k` with `p` in the fundamental group
(Fact 8.1(a)). This file collects the simple facts about them that Theorem 4.1 needs: how they move the walls of a
curve, and what a conjugator does to them.
-/

noncomputable section

namespace MappingClasses

open Equiv

variable {T T' : Triangulation} [T.IsClosed] {f f' φ χ ψ : Perm Cusp} {p : Perm T.Circle} {x y : T.Circle} {k : ℕ}

namespace Triangulation

/-- The lifts of all powers of `f`. -/
def liftsOfPowers (hf : IsLift T T f) : Subgroup (Perm T.Circle) where
  carrier := {g | ∃ p ∈ T.pi, ∃ r : ℤ, g = p * T.act f ^ r}
  one_mem' := ⟨1, one_mem _, 0, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨p, hp, r, rfl⟩ ⟨q, hq, s, rfl⟩
    exact ⟨_, mul_mem hp (conj_mem_pi (zpow_mem (act_mem_mod hf) r) hq), r + s, by simp [zpow_add, mul_assoc]⟩
  inv_mem' := by
    rintro _ ⟨p, hp, r, rfl⟩
    exact ⟨_, conj_mem_pi (zpow_mem (act_mem_mod hf) (-r)) (inv_mem hp), -r, by simp [mul_assoc]⟩

/-- A curve has a finite orbit if a lift of a power takes one of its walls to another, in either direction. -/
theorem closedFiniteOrbit_of_apply_mem_walls (hf : IsLift T T f) (pos : 0 < k) (hp : p ∈ T.pi) (hy : y ∈ x.walls)
    (h : (p * T.act f ^ k) y ∈ x.walls) : T.ClosedFiniteOrbit f x := by
  have hg := pow_mem (act_mem_mod hf) k
  have finite : T.ClosedFiniteOrbit f y := by
    have := Circle.apply_mem_walls (inv_mem hp) h
    rw [← Circle.walls_eq hy, ← Perm.mul_apply, inv_mul_cancel_left] at this
    obtain ⟨q, hq, eq | eq⟩ := this
    · exact ⟨k, pos, q, hq, eq⟩
    · have same : y.rev.SameCurve ((T.act f ^ k) y) := ⟨q, hq, eq⟩
      refine ⟨k + k, by omega, ?_⟩
      rw [pow_add]
      exact Circle.SameCurve.trans (by simpa only [Circle.rev_rev, Circle.rev_apply hg] using same.rev) (same.apply hg)
  exact finite.of_mem_walls hf ((Circle.walls_eq hy).symm ▸ x.self_mem_walls)

/-- The images of a curve with an infinite orbit have no wall in common. -/
theorem eq_of_pow_apply_eq_pow_apply (hf : IsLift T T f) (infinite : ¬ T.ClosedFiniteOrbit f x) {z : T.Circle} {m n : ℕ}
    (hy : y ∈ x.walls) (hz : z ∈ x.walls) (eq : (T.act f ^ m) y = (T.act f ^ n) z) : m = n := by
  wlog le : m ≤ n generalizing m n y z
  · exact (this hz hy eq.symm (by omega)).symm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [pow_add, Perm.mul_apply, (T.act f ^ m).injective.eq_iff] at eq
  exact by_contra fun ne =>
    infinite (closedFiniteOrbit_of_apply_mem_walls (k := k) hf (by omega) (one_mem _) hz (by rwa [one_mul, ← eq]))

/-- Every lift of a power of a pseudo-Anosov class is pseudo-Anosov on the punctured surface. -/
theorem IsClosedPower.isPseudoAnosov (h : T.IsClosedPower φ f) (hf : IsLift T T f) (pA : T.ClosedPseudoAnosov f) :
    T.IsPseudoAnosov φ :=
  ⟨h.not_isPeriodic hf pA.1,
    fun _ finite => pA.2 _ ((h.closedFiniteOrbit_iff hf).1 (finite.closedFiniteOrbit h.isLift))⟩

end Triangulation

open Triangulation

/-- A conjugator takes the lifts of `f ^ k` to lifts of `f' ^ k`. -/
theorem ClosedConjugates.exists_act_eq (h : ClosedConjugates T T' χ f f') (hf : IsLift T T f) (hf' : IsLift T' T' f')
    (hφ : IsLift T T φ) (hp : p ∈ T.pi) (eq : T.act φ = p * T.act f ^ k) :
    ∃ p' ∈ T'.pi, T'.act (χ * φ * χ⁻¹) = p' * T'.act f' ^ k := by
  have := h.isLift.isClosed
  have conj {φ : Perm Cusp} (hφ : IsLift T T φ) : IsLift T' T' (χ * φ * χ⁻¹) := (h.isLift.mul hφ).mul h.isLift.inv
  have push := hφ.mul (hf.pow k).inv
  have mem := h.isLift.act_conj_mem_pi push
    (by rwa [act_mul hφ (hf.pow k).inv, act_inv (hf.pow k), act_pow hf, eq, mul_inv_cancel_right])
  obtain ⟨q, hq, power⟩ := exists_pi_mul_pow (act_mem_mod hf') h.mem k
  rw [← act_mul ((conj hf).mul hf'.inv) hf', inv_mul_cancel_right, ← act_pow (conj hf), conj_pow] at power
  refine ⟨_, mul_mem mem hq, ?_⟩
  rw [mul_assoc _ q, ← power, ← act_mul (conj push) (conj (hf.pow k))]
  simp [mul_assoc]

/-- No curve has a finite orbit under a conjugate of a pseudo-Anosov class. -/
theorem ClosedConjugates.not_closedFiniteOrbit (h : ClosedConjugates T T' χ f f') (hf : IsLift T T f)
    (hf' : IsLift T' T' f') (pA : T.ClosedPseudoAnosov f) (x' : T'.Circle) : ¬ T'.ClosedFiniteOrbit f' x' := by
  obtain ⟨x, rfl⟩ := h.isLift.circle.surjective x'
  exact mt (h.closedFiniteOrbit_circle hf hf' x).1 (pA.2 x)

/-- If `χ * f ^ t` is isotopic to a conjugator, then `χ` is a conjugator. -/
theorem ClosedConjugates.of_mul_zpow (h : ClosedConjugates T T' ψ f f') (hf : IsLift T T f) (hf' : IsLift T' T' f')
    (hχ : IsLift T T' χ) {t : ℤ} (isotopic : T'.act (ψ * (χ * f ^ t)⁻¹) ∈ T'.pi) : ClosedConjugates T T' χ f f' := by
  have := hχ.isClosed
  have hP := h.isLift.mul (hχ.mul (hf.zpow t)).inv
  have hc := ((h.isLift.mul hf).mul h.isLift.inv).mul hf'.inv
  have mem := mul_mem (mul_mem (inv_mem isotopic) h.mem) (hf'.act_conj_mem_pi hP isotopic)
  rw [← act_inv hP, ← act_mul hP.inv hc, ← act_mul (hP.inv.mul hc) ((hf'.mul hP).mul hf'.inv)] at mem
  exact ⟨hχ, by simpa [mul_assoc, ((Commute.refl f).zpow_left t).left_comm] using mem⟩

end MappingClasses
