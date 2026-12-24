import Shared.Algebra.Groups.Cycles
import MappingClasses.Groups.Domain

/-!
# The rank of the deck group

The deck group is free of rank `1 - χ`. We need this in the form that counts its homomorphisms to `ℤ/2`: a cocycle on
the edges is a homomorphism together with a function on the triangles, up to a constant.
-/

noncomputable section

namespace MappingClasses

open Equiv

/-- The number of cycles of a permutation of prime order without fixed points. -/
private theorem numCycles_mul {n p : ℕ} [Fact p.Prime] {σ : Perm (Fin n)} (pow : σ ^ p = 1) (free : ∀ x, σ x ≠ x) :
    σ.numCycles * p = n := by
  have support : σ.support = .univ := Finset.eq_univ_of_forall fun x => Perm.mem_support.2 (free x)
  have sum := σ.sum_cycleType
  rw [Perm.cycleType_of_pow_prime_eq_one pow] at sum
  simpa [Perm.numCycles_eq_card_cycleType_add, support] using sum

private theorem numCycles_rev (T : Triangulation) : T.rev.numCycles * 2 = T.size :=
  numCycles_mul (Equiv.ext T.rev_rev) T.rev_ne

private theorem numCycles_next (T : Triangulation) : T.next.numCycles * 3 = T.size :=
  numCycles_mul (Equiv.ext T.next_next_next) T.next_ne

/-- The deck group has `2 ^ (1 - χ)` homomorphisms to `ℤ/2`. -/
theorem Triangulation.card_hom_deck (T : Triangulation) :
    Nat.card (T.deck →* Multiplicative (ZMod 2)) = 2 ^ (T.size / 6 + 1) := by
  let A := Multiplicative (ZMod 2)
  have inv : ∀ a : A, a⁻¹ = a := by decide
  obtain ⟨D, polygon⟩ := T.exists_isPolygon
  let Cocycle := {c : Fin T.size → A // ∀ e, c (T.rev e) = c e}
  let Gauge := {h : Fin T.size → A // ∀ e, h (T.next e) = h e}
  let base : Fin T.size := ⟨0, T.size_pos⟩
  let pairing (e : Fin T.size) : T.deck := ⟨D.pairing e, D.pairing_mem e⟩
  have pairing_rev (e) : pairing (T.rev e) = (pairing e)⁻¹ := Subtype.ext (D.isCocycle e)
  let combine (a : (T.deck →* A) × Gauge) : A × Cocycle :=
    (a.2.1 base, ⟨fun e => a.1 (pairing e) * (a.2.1 e * a.2.1 (T.rev e)), fun e => by
      simp only [pairing_rev, map_inv, inv, T.rev_rev, mul_comm]⟩)
  have bijective : combine.Bijective := by
    refine ⟨fun (f, h) (f', h') eq => ?_, fun (a, c) => ?_⟩
    · have same (e) : f (pairing e) * (h.1 e * h.1 (T.rev e)) = f' (pairing e) * (h'.1 e * h'.1 (T.rev e)) :=
        congrArg (·.2.1 e) eq
      obtain rfl : h = h' := Subtype.ext <| funext fun e => by
        induction polygon e with
        | refl => exact congrArg Prod.fst eq
        | @tail e _ _ step ih =>
          obtain rfl | ⟨rfl, diagonal⟩ := step
          · rw [h.2, h'.2, ih]
          · simpa [show pairing e = 1 from Subtype.ext diagonal, ih] using same e
      rw [D.hom_ext fun e => mul_right_cancel (same e)]
    · have hc : T.IsCocycle c.1 := fun e => (c.2 e).trans (inv _).symm
      refine ⟨(hc.hom, ⟨fun e => a * T.develop c.1 (D.corner e) (D.corner (T.next e)),
        fun e => congrArg _ (hc.develops.next (D.triangle e))⟩), Prod.ext ?_ (Subtype.ext (funext fun e => ?_))⟩
      · simp only [combine, base, D.corner_base, D.corner_next_base, hc.develops.base, mul_one]
      · simp only [combine, pairing, hc.hom_apply, D.holonomy_pairing hc]
        exact (by decide : ∀ a u v c : A, u * c * v⁻¹ * (a * u * (a * v)) = c) _ _ _ _
  have count := Nat.card_eq_of_bijective _ bijective
  have edges := numCycles_rev T
  have triangles := numCycles_next T
  rw [Nat.card_prod, Nat.card_prod, Perm.card_invariant_fun, Perm.card_invariant_fun,
    show Nat.card A = 2 from Nat.card_eq_fintype_card, ← pow_succ',
    show T.rev.numCycles + 1 = T.size / 6 + 1 + T.next.numCycles by omega, pow_add] at count
  exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) count

end MappingClasses
