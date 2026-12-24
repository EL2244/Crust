import MappingClasses.Periodic.Defs
import MappingClasses.Cover.Lifts

/-!
# The order of a periodic class, and the group of its lifts

The lifts of the powers of a class of order `q` form a group, which we call its *overgroup*. It maps onto `ℤ/q`, and the
kernel is the deck group. This map is the monodromy `ρ` in the proof of Lemma 7.3.
-/

noncomputable section

namespace MappingClasses

open Equiv

namespace Triangulation

variable {T : Triangulation} {g ψ : Perm Cusp}

/-- The lifts of all powers of `g`. For a periodic class this is the fundamental group of the quotient orbifold. -/
def overgroup (T : Triangulation) (g : Perm Cusp) : Subgroup (Perm Cusp) := T.deck ⊔ Subgroup.zpowers g

theorem deck_le_overgroup : T.deck ≤ T.overgroup g := le_sup_left

theorem self_mem_overgroup : g ∈ T.overgroup g := Subgroup.mem_sup_right (Subgroup.mem_zpowers g)

private theorem mul_mem_coset (hg : IsLift T T g) {φ : Perm Cusp} {i j : ℤ} (hφ : φ * (g ^ i)⁻¹ ∈ T.deck)
    (hψ : ψ * (g ^ j)⁻¹ ∈ T.deck) : φ * ψ * (g ^ (i + j))⁻¹ ∈ T.deck := by
  simpa [zpow_add, mul_assoc] using mul_mem hφ ((hg.zpow i).conj_mem hψ)

theorem mem_overgroup (hg : IsLift T T g) {ψ : Perm Cusp} : ψ ∈ T.overgroup g ↔ ∃ j : ℤ, ψ * (g ^ j)⁻¹ ∈ T.deck := by
  rw [overgroup, ← SetLike.mem_coe,
    Subgroup.coe_mul_of_right_le_normalizer_left _ _ (Subgroup.zpowers_le.2 fun γ => (hg.conj_mem_iff γ).symm)]
  exact ⟨by rintro ⟨δ, mem, _, ⟨j, rfl⟩, rfl⟩; exact ⟨j, by simpa⟩, fun ⟨j, mem⟩ => ⟨_, mem, _, ⟨j, rfl⟩, by simp⟩⟩

theorem isLift_of_mem_overgroup (hg : IsLift T T g) (mem : ψ ∈ T.overgroup g) : IsLift T T ψ := by
  obtain ⟨j, mem⟩ := (mem_overgroup hg).1 mem
  simpa using (hg.zpow j).deck_mul mem

theorem IsPeriodic.isLeast_order (h : T.IsPeriodic g) : IsLeast {n | 0 < n ∧ g ^ n ∈ T.deck} (T.order g) :=
  isLeast_orderMod h

theorem IsPeriodic.order_pos (h : T.IsPeriodic g) : 0 < T.order g := h.isLeast_order.1.1

theorem IsPeriodic.pow_order_mem (h : T.IsPeriodic g) : g ^ T.order g ∈ T.deck := h.isLeast_order.1.2

theorem IsPeriodic.exists_lt_order (h : T.IsPeriodic g) (hg : IsLift T T g) (mem : ψ ∈ T.overgroup g) :
    ∃ j < T.order g, ψ * (g ^ j)⁻¹ ∈ T.deck := by
  obtain ⟨i, mem⟩ := (mem_overgroup hg).1 mem
  obtain ⟨j, lt, eq⟩ := Int.existsUnique_equiv_nat i (Int.natCast_pos.2 h.order_pos)
  exact ⟨j, by omega, by simpa [zpow_sub, mul_assoc] using mul_mem mem (zpow_mem_iff_orderMod_dvd.2 eq.dvd)⟩

/-! ## The monodromy -/

/-- The monodromy of the covering of the quotient takes the lifts of `g ^ j` to `j`. -/
def IsMonodromy {q : ℕ} (ρ : T.overgroup g →* Multiplicative (ZMod q)) : Prop :=
  ∀ (ψ : T.overgroup g) (j : ℤ), ρ ψ = .ofAdd (j : ZMod q) ↔ ψ.1 * (g ^ j)⁻¹ ∈ T.deck

/-- A class of order `q` has a monodromy with values in `ℤ/q`. -/
theorem exists_isMonodromy (hg : IsLift T T g) {q : ℕ} (order : T.order g = q) :
    ∃ ρ : T.overgroup g →* Multiplicative (ZMod q), IsMonodromy ρ := by
  choose d mem using fun ψ : T.overgroup g => (mem_overgroup hg).1 ψ.2
  have spec (ψ : T.overgroup g) (j : ℤ) :
      Multiplicative.ofAdd (d ψ : ZMod q) = .ofAdd (j : ZMod q) ↔ ψ.1 * (g ^ j)⁻¹ ∈ T.deck := by
    rw [Multiplicative.ofAdd.injective.eq_iff, eq_comm, ZMod.intCast_eq_intCast_iff_dvd_sub, ← order,
      Triangulation.order, ← zpow_mem_iff_orderMod_dvd, ← Subgroup.mul_mem_cancel_left _ (mem ψ)]
    simp [zpow_sub, mul_assoc]
  refine ⟨MonoidHom.mk' (fun ψ => .ofAdd (d ψ : ZMod q)) fun φ ψ => ?_, spec⟩
  rw [(spec (φ * ψ) _).2 (mul_mem_coset hg (mem φ) (mem ψ)), Int.cast_add, ofAdd_add]

namespace IsMonodromy

variable {q : ℕ} {ρ : T.overgroup g →* Multiplicative (ZMod q)} (hρ : IsMonodromy ρ)
include hρ

theorem eq_natCast_iff (ψ : T.overgroup g) (j : ℕ) : ρ ψ = .ofAdd (j : ZMod q) ↔ ψ.1 * (g ^ j)⁻¹ ∈ T.deck := by
  simpa using hρ ψ j

theorem eq_one_iff (ψ : T.overgroup g) : ρ ψ = 1 ↔ ψ.1 ∈ T.deck := by simpa using hρ ψ 0

theorem surjective : Function.Surjective ρ := fun a => by
  obtain ⟨j, eq⟩ := ZMod.intCast_surjective a.toAdd
  exact ⟨⟨g ^ j, zpow_mem self_mem_overgroup j⟩, ((hρ _ j).2 (by simp)).trans (congrArg _ eq)⟩

/-- The deck group has no torsion, so the monodromy keeps finite orders. -/
theorem orderOf_eq {ψ : T.overgroup g} (finite : IsOfFinOrder ψ) : orderOf (ρ ψ) = orderOf ψ := by
  refine orderOf_eq_orderOf_iff.2 fun n => ?_
  rw [← map_pow, hρ.eq_one_iff]
  obtain ⟨k, pos, eq⟩ := (finite.pow (n := n)).exists_pow_eq_one
  exact ⟨fun mem => Subtype.ext (eq_one_of_pow_eq_one mem pos (congrArg Subtype.val eq)), fun eq => eq ▸ one_mem _⟩

end IsMonodromy

end Triangulation

end MappingClasses
