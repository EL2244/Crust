import Mathlib
import Shared.Algebra.Groups.Permutations

/-!
# The number of cycles of a permutation

A function is invariant under `σ` exactly when it is constant on each cycle, which gives `|β| ^ (number of cycles)` invariant
functions.
-/

namespace Equiv.Perm

variable {α β : Type*} {σ τ : Perm α} {x y z : α}

theorem sameCycle_apply_self (σ : Perm α) (x : α) : SameCycle σ x (σ x) := ⟨1, by simp⟩

/-- An invariant function is constant on each cycle. -/
theorem SameCycle.apply_eq_of_invariant (h : SameCycle σ x y) {f : α → β} (hf : ∀ x, f (σ x) = f x) : f x = f y := by
  let H : Subgroup (Perm α) :=
    { carrier := {τ | ∀ x, f (τ x) = f x}
      one_mem' _ := _root_.rfl
      mul_mem' h h' x := (h _).trans (h' x)
      inv_mem' {τ} h x := by simpa using (h (τ⁻¹ x)).symm }
  obtain ⟨i, rfl⟩ := h
  exact (H.zpow_mem hf i x).symm

section Finite

variable [Finite α]

theorem numCycles_eq_card_quotient (σ : Perm α) : σ.numCycles = Nat.card (Quotient (SameCycle.setoid σ)) := by
  rw [numCycles, ← Nat.card_coe_set_eq]
  refine (Nat.card_congr (.ofBijective (Quotient.lift (Set.rangeFactorization fun x => {y | σ.SameCycle x y})
    fun x y (h : σ.SameCycle x y) => Subtype.ext (Set.ext fun _ => ⟨h.symm.trans, h.trans⟩)) ⟨?_, ?_⟩)).symm
  · rintro ⟨x⟩ ⟨y⟩ h
    exact Quot.sound ((Set.ext_iff.1 (congrArg Subtype.val h) y).2 (SameCycle.refl σ y))
  · rintro ⟨_, x, rfl⟩
    exact ⟨Quotient.mk _ x, rfl⟩

/-- A labelling that takes every value, and gives the same label to exactly the points of a cycle, counts the cycles. -/
theorem numCycles_eq_card {f : α → β} (hf : f.Surjective) (h : ∀ x y, σ.SameCycle x y ↔ f x = f y) :
    σ.numCycles = Nat.card β := by
  rw [numCycles_eq_card_quotient]
  refine Nat.card_congr (.ofBijective (Quotient.lift f fun x y => (h x y).1) ⟨?_, hf.forall.2 fun x => ⟨Quotient.mk _ x, rfl⟩⟩)
  rintro ⟨x⟩ ⟨y⟩ e
  exact Quot.sound ((h x y).2 e)

@[simp] theorem numCycles_one : (1 : Perm α).numCycles = Nat.card α :=
  numCycles_eq_card Function.surjective_id fun _ _ => sameCycle_one

@[simp] theorem numCycles_inv (σ : Perm α) : σ⁻¹.numCycles = σ.numCycles := by simp only [numCycles, sameCycle_inv]

@[simp] theorem numCycles_conj (σ τ : Perm α) : (τ * σ * τ⁻¹).numCycles = σ.numCycles := by
  rw [σ.numCycles_eq_card_quotient]
  exact numCycles_eq_card (Quotient.mk_surjective.comp τ⁻¹.surjective) fun _ _ =>
    sameCycle_conj.trans (Quotient.eq (r := SameCycle.setoid σ)).symm

theorem numCycles_le_card (σ : Perm α) : σ.numCycles ≤ Nat.card α :=
  σ.numCycles_eq_card_quotient.trans_le (Nat.card_le_card_of_surjective _ Quotient.mk_surjective)

/-- An invariant function is a free choice of one value for each cycle. -/
theorem card_invariant_fun (σ : Perm α) (β : Type*) :
    Nat.card {f : α → β // ∀ x, f (σ x) = f x} = Nat.card β ^ σ.numCycles := by
  rw [numCycles_eq_card_quotient, ← Nat.card_fun]
  exact Nat.card_congr
    { toFun f := Quotient.lift f.1 fun _ _ h => SameCycle.apply_eq_of_invariant h f.2
      invFun f := ⟨fun x => f (Quotient.mk _ x), fun x => congrArg f (Quot.sound (σ.sameCycle_apply_self x).symm)⟩
      left_inv _ := rfl
      right_inv f := funext (by rintro ⟨x⟩; rfl) }

end Finite

variable [Fintype α] [DecidableEq α]

/-- `cycleType` lists the cycles of length at least two, and the others are the fixed points. -/
theorem numCycles_eq_card_cycleType_add (σ : Perm α) :
    σ.numCycles = σ.cycleType.card + (Fintype.card α - σ.support.card) := by
  let f (x : α) : σ.cycleFactorsFinset ⊕ (σ.supportᶜ : Finset α) :=
    if h : x ∈ σ.support then .inl ⟨σ.cycleOf x, cycleOf_mem_cycleFactorsFinset_iff.2 h⟩
    else .inr ⟨x, Finset.mem_compl.2 h⟩
  rw [numCycles_eq_card (f := f), Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe,
    Finset.card_compl, cycleType_def, Multiset.card_map, Finset.card_val]
  · rintro (⟨c, hc⟩ | ⟨x, hx⟩)
    · obtain ⟨x, hx⟩ := (mem_cycleFactorsFinset_iff.1 hc).1.nonempty_support
      exact ⟨x, (dite_eq_left (mem_cycleFactorsFinset_support_le hc hx)).trans
        (congrArg Sum.inl (Subtype.ext (cycle_is_cycleOf hx hc).symm))⟩
    · exact ⟨x, dite_eq_right (Finset.mem_compl.1 hx)⟩
  · intro x y
    by_cases hx : x ∈ σ.support <;> by_cases hy : y ∈ σ.support <;>
      simp only [f, hx, hy, ↓reduceDIte, Sum.inl.injEq, Sum.inr.injEq, Subtype.mk.injEq, reduceCtorEq, iff_false]
    · exact sameCycle_iff_cycleOf_eq_of_mem_support hx hy
    · exact fun h => hy (h.mem_support_iff.1 hx)
    · exact fun h => hx (h.mem_support_iff.2 hy)
    · exact ⟨fun h => h.eq_of_left (notMem_support.1 hx), fun h => h.sameCycle σ⟩

theorem numCycles_eq_card_parts (σ : Perm α) : σ.numCycles = σ.partition.parts.card := by
  rw [numCycles_eq_card_cycleType_add, parts_partition, Multiset.card_add, Multiset.card_replicate]

end Equiv.Perm
