import AndGates.Average.Linear
import AndGates.Checks.Explicit
import AndGates.Checks.RandomFunction
import AndGates.TwoInputs

/-!
# Checks on the definitions

Multiplicative complexity has the values that it is known to have, and the objects in our hypotheses exist. The checks on
explicit and on hard functions are in `Checks/Explicit.lean`, `extractors_exist` is in `Checks/RandomFunction.lean`, and
`Checks/Examples.lean` has examples for the definitions.
-/

namespace AndGates

open Complexity Module

theorem minimum_attained : MinimumAttained := fun _ _ => exists_optimal_circuit

theorem free_iff_affine : FreeIffAffine := by
  intro n f
  rw [← Nat.le_zero, MC_le_iff, hasAnds_iff, ← mem_affine_iff]
  exact ⟨fun ⟨_, .start, h⟩ => h, fun h => ⟨_, .start, h⟩⟩

/-- The lower bound is by the classical method. With fewer gates the product would be affine on a plane through the
all-ones input, and so it would be 1 at a second point. -/
theorem product_of_all_bits : ProductOfAllBits := by
  refine fun n => le_antisymm (MC_le_iff.2 ?_) ?_
  · cases n with
    | zero => simpa using HasAnds.const (1 : 𝔽₂)
    | succ n => exact .prod fun i => .linear (.proj i : Vec (n + 1) →ₗ[𝔽₂] 𝔽₂)
  · obtain ⟨W, circuit, output⟩ := hasAnds_iff.1 ((MC_le_iff (f := fun x : Vec n => ∏ i, x i)).1 le_rfl)
    obtain ⟨U, -, dim, isAffine⟩ := circuit.make_affine 1 0
    obtain ⟨l, hl⟩ := isAffine output
    have trivial : U ⊓ LinearMap.ker l = ⊥ := (Submodule.eq_bot_iff _).2 fun u ⟨hu, zero⟩ => funext fun i => by
      have one : ∏ i, (1 + u i) = 1 := by simpa [show l u = 0 from zero] using hl u hu
      exact (by decide : ∀ a : 𝔽₂, 1 + a ≠ 0 → a = 0) _ (Finset.prod_ne_zero_iff.1 (one.trans_ne one_ne_zero) i (by simp))
    have line := finrank_le_finrank_inf_ker U l
    rw [trivial, finrank_bot] at line
    rw [finrank_fin_fun] at dim
    omega

theorem fields_exist : FieldsExist := fun _ => BinaryField.nonempty

/-- A generator of the multiplicative group serves as `θ`. -/
theorem constructions_exist : ConstructionsExist := by
  intro q m χ e s γ τ A h
  have slack := h.slack
  have he : 0 < e := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt h.rank)
  have hr : 0 < e * χ := Nat.mul_pos he (by omega)
  have hq : 0 < q := by have := h.room; omega
  have hm := (Nat.pow_le_pow_iff_right one_lt_two).1 ((Nat.le_mul_of_pos_left _ hq).trans h.seed)
  obtain ⟨E⟩ := fields_exist m (by omega)
  obtain ⟨K⟩ := fields_exist χ (by omega)
  obtain ⟨L⟩ := fields_exist (e * χ) hr
  obtain ⟨θ, generates⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Kˣ)
  refine ⟨E, K, L, .ofFinrankEq _ _ (by simp [finrank_pi_fintype, K.finrank_eq, L.finrank_eq]), θ, ?_⟩
  rw [orderOf_units, generates, Nat.card_units, Nat.card_eq_fintype_card, K.card_eq]
  calc q ⌈/⌉ χ ≤ e * (q ⌈/⌉ χ) := Nat.le_mul_of_pos_left _ he
    _ ≤ e * (q ⌈/⌉ χ) * 2 ^ τ := Nat.le_mul_of_pos_right _ τ.two_pow_pos
    _ ≤ 2 ^ γ := h.list
    _ ≤ 2 ^ χ - 1 := Nat.le_sub_one_of_lt (Nat.pow_lt_pow_right one_lt_two (by omega))

end AndGates
