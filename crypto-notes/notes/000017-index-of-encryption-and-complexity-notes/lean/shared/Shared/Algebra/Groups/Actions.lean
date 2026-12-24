import Shared.Algebra.Groups.Defs

/-!
# Counting with orbits and stabilizers

A uniform group element sends a point to a uniform point of its orbit. The orbit–stabilizer theorem and Burnside's lemma are
restated with `Set.ncard`, which asks for no `Fintype` instances.
-/

open Finset

variable {G α : Type*} [Group G] [MulAction G α] {a b : α} {g : G}

namespace MulAction

/-! ## Membership -/

theorem mem_stabilizer_smul_iff {h : G} : h ∈ stabilizer G (g • a) ↔ g⁻¹ * h * g ∈ stabilizer G a := by
  simp only [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]

/-! ## Orbit and stabilizer -/

variable (G)

/-- **The orbit–stabilizer theorem.** -/
theorem ncard_orbit_mul_card_stabilizer (a : α) : (orbit G a).ncard * Nat.card (stabilizer G a) = Nat.card G := by
  rw [← index_stabilizer, Subgroup.index_mul_card]

theorem ncard_orbit_dvd_card (a : α) : (orbit G a).ncard ∣ Nat.card G := ⟨_, (ncard_orbit_mul_card_stabilizer G a).symm⟩

/-- Every point of the orbit of `a` is reached by equally many group elements. -/
theorem card_filter_smul_eq [Fintype G] [DecidableEq α] (h : b ∈ orbit G a) :
    #{g : G | g • a = b} = Nat.card (stabilizer G a) := by
  obtain ⟨x, rfl⟩ := h
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact card_equiv (Equiv.mulLeft x⁻¹) fun g => by simp [mul_smul, inv_smul_eq_iff]

/-- In a transitive action, a uniform group element sends `a` to `b` with probability `1 / |α|`. -/
theorem card_mul_card_filter_smul_eq [Fintype G] [Fintype α] [DecidableEq α] [IsPretransitive G α] (a b : α) :
    Fintype.card α * #{g : G | g • a = b} = Fintype.card G := by
  rw [card_filter_smul_eq G (exists_smul_eq G a b), ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    ← index_stabilizer_of_transitive G a, Subgroup.index_mul_card]

/-- A sum over the group is a multiple of the sum over the orbit. -/
theorem sum_smul_eq_sum_orbit [Fintype G] [DecidableEq α] {M : Type*} [AddCommMonoid M] (a : α) (f : α → M) :
    ∑ g : G, f (g • a) = Nat.card (stabilizer G a) • ∑ b ∈ univ.image fun g : G => g • a, f b := by
  rw [sum_comp f fun g : G => g • a, smul_sum]
  refine sum_congr rfl fun b hb => ?_
  rw [card_filter_smul_eq G (by simpa [mem_orbit_iff] using hb)]

/-- In a transitive action, the average of `f (g • a)` over the group is the average of `f`. -/
theorem card_smul_sum_smul [Fintype G] [Fintype α] [IsPretransitive G α] {M : Type*} [AddCommMonoid M] (a : α)
    (f : α → M) : Fintype.card α • ∑ g : G, f (g • a) = Fintype.card G • ∑ b, f b := by
  classical
  have : (univ.image fun g : G => g • a) = univ := eq_univ_of_forall fun b => by simpa using exists_smul_eq G a b
  rw [sum_smul_eq_sum_orbit, this, smul_smul, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    ← index_stabilizer_of_transitive G a, Subgroup.index_mul_card]

/-! ## Counting orbits -/

variable (α)

theorem card_filter_mk_eq [Fintype α] [DecidableEq (orbitRel.Quotient G α)] (a : α) :
    #{b | Quotient.mk (orbitRel G α) b = Quotient.mk _ a} = (orbit G a).ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext b
  simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
  exact ⟨fun h => Quotient.exact h, fun h => Quotient.sound (s := orbitRel G α) h⟩

/-- The orbits partition the set. -/
theorem card_eq_sum_ncard_orbit [Finite α] [Fintype (orbitRel.Quotient G α)] :
    Nat.card α = ∑ ω : orbitRel.Quotient G α, (orbit G ω.out).ncard := by
  classical
  have := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card, ← card_univ,
    card_eq_sum_card_fiberwise (f := Quotient.mk (orbitRel G α)) (t := univ) fun _ _ => by simp]
  exact sum_congr rfl fun ω _ => by rw [← card_filter_mk_eq, Quotient.out_eq]

/-- **Burnside's lemma.** The number of orbits is the average number of fixed points. -/
theorem sum_ncard_fixedBy [Fintype G] [Finite α] :
    ∑ g : G, (fixedBy α g).ncard = Nat.card (orbitRel.Quotient G α) * Fintype.card G := by
  classical
  have := Fintype.ofFinite α
  simpa only [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] using sum_card_fixedBy_eq_card_orbits_mul_card_group G α

end MulAction
