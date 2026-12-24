import MappingClasses.Closed.Singular.Powers

/-!
# Conjugate classes of closed surfaces

Conjugacy on closed surfaces is symmetric, does not depend on the lifts to the circle of cusps, and preserves
periodicity.
-/

noncomputable section

namespace MappingClasses

open Equiv

open Triangulation

variable {T T' : Triangulation} [T.IsClosed] {ψ f f' g g' : Perm Cusp}

/-- The inverse of a conjugator conjugates the classes the other way. -/
theorem ClosedConjugates.symm (h : ClosedConjugates T T' ψ f f') (hf : IsLift T T f) (hf' : IsLift T' T' f') :
    ClosedConjugates T' T ψ⁻¹ f' f := by
  have := h.isLift.isClosed
  have lift := ((h.isLift.mul hf).mul h.isLift.inv).mul hf'.inv
  exact ⟨h.isLift.inv,
    by simpa [mul_assoc] using h.isLift.inv.act_conj_mem_pi lift.inv ((act_inv lift).symm ▸ inv_mem h.mem)⟩

/-- Conjugacy does not depend on the lifts that represent the classes. -/
theorem ClosedConjugates.congr (h : ClosedConjugates T T' ψ f f') (hf : IsLift T T f) (hf' : IsLift T' T' f')
    (same : g * f⁻¹ ∈ T.deck) (same' : g' * f'⁻¹ ∈ T'.deck) : ClosedConjugates T T' ψ g g' := by
  have := h.isLift.isClosed
  have lift := ((h.isLift.mul hf).mul h.isLift.inv).mul hf'.inv
  have last := IsLift.of_mem (inv_mem same')
  refine ⟨h.isLift, ?_⟩
  rw [show ψ * g * ψ⁻¹ * g'⁻¹ = ψ * (g * f⁻¹) * ψ⁻¹ * (ψ * f * ψ⁻¹ * f'⁻¹ * (g' * f'⁻¹)⁻¹) by simp [mul_assoc],
    act_deck_mul ((h.isLift.conj_mem_iff _).2 same) (lift.mul last), act_mul lift last, act_of_mem (inv_mem same'),
    mul_one]
  exact h.mem

/-- A conjugate of a periodic class is periodic. -/
theorem ClosedConjugates.closedPeriodic (h : ClosedConjugates T T' ψ f f') (hf : IsLift T T f) (hf' : IsLift T' T' f')
    (periodic : T.ClosedPeriodic f) : T'.ClosedPeriodic f' := by
  have := h.isLift.isClosed
  obtain ⟨n, pos, mem⟩ := periodic
  obtain ⟨p, hp, eq⟩ := h.exists_act_eq (k := n) hf hf' (.one T) (inv_mem mem) (by rw [act_one, inv_mul_cancel])
  rw [mul_one, mul_inv_cancel, act_one] at eq
  exact ⟨n, pos, eq_inv_of_mul_eq_one_right eq.symm ▸ inv_mem hp⟩

end MappingClasses
