import OwnKey.Definitions
import Shared.Complexity.Math.Roots
import Shared.LinearAlgebra.GrowthTactic

/-! # Choosing a block length -/

namespace OwnKey
open Filter

theorem subexponential_mono {s s' : ℝ} {n : ℕ} (pos : 0 < n) (le : s ≤ s') : subexponential s n ≤ subexponential s' n :=
  Nat.floor_le_floor <| Real.rpow_le_rpow_of_exponent_le one_le_two <|
    Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 pos) le

theorem superpolynomial_quasiPolynomial {γ : ℝ} (one_lt : 1 < γ) : Shared.Superpolynomial (quasiPolynomial γ) :=
  fun c => by growth

namespace BlockLengths
variable (N : BlockLengths) {p : ℕ → Prop}

/-- What holds for all large numbers holds for all large block lengths. -/
theorem eventually (h : ∀ᶠ n in atTop, p n) : ∀ᶠ n in N.large, p n := h.filter_mono inf_le_left

/-- There is a block length with the property p near every large number. -/
theorem exists_near (h : ∀ᶠ n in N.large, p n) : ∀ᶠ y in atTop, ∃ n, y ≤ n ∧ n ≤ 2 * y ∧ p n := by
  obtain ⟨n₀, good⟩ := eventually_atTop.1 (eventually_inf_principal.1 h)
  filter_upwards [N.dense, eventually_ge_atTop n₀] with y ⟨n, member, lower, upper⟩ large
  exact ⟨n, lower, upper, good n (large.trans lower) member⟩

/-- There is a block length with the property p just below the a-th root of every large number. -/
theorem exists_root (h : ∀ᶠ n in N.large, p n) {a : ℕ} (pos : 0 < a) :
    ∀ᶠ L in atTop, ∃ n, n ^ a ≤ L ∧ L ≤ n ^ (a + 1) ∧ p n := by
  obtain ⟨y₀, near⟩ := eventually_atTop.1 (N.exists_near (h.and (N.eventually (eventually_gt_atTop (4 ^ a)))))
  filter_upwards [eventually_ge_atTop ((2 * y₀) ^ a)] with L large
  have root_large : 2 * y₀ ≤ a.nthRoot L := (Nat.le_nthRoot_iff pos.ne').2 large
  obtain ⟨n, lower, upper, good, n_large⟩ := near (a.nthRoot L / 2) (by omega)
  have n_pos : 0 < n := Nat.zero_lt_of_lt n_large
  refine ⟨n, (Nat.le_nthRoot_iff pos.ne').1 (by omega), ?_, good⟩
  calc L ≤ (4 * n) ^ a := ((Nat.nthRoot_lt_iff pos.ne').1 (by omega)).le
    _ ≤ n ^ (a + 1) := by rw [mul_pow, pow_succ']; exact Nat.mul_le_mul_right _ n_large.le

end BlockLengths
end OwnKey
