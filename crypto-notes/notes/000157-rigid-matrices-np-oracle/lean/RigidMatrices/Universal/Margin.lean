import RigidMatrices.Checking.Basic
import Shared.LinearAlgebra.GrowthTactic

/-!
# A margin for the logarithmic factors

The counting argument applies a verifier to itself, so its logarithmic factors cannot be fixed in advance. We leave room
for all of them at once, with a factor `2 ^ (√ν / 16)`.
-/

namespace RigidMatrices

open Filter

/-- The logarithm of the factor that we set aside. -/
def margin (ν : ℕ) : ℕ := ν.sqrt / 16

theorem margin_le (ν : ℕ) : margin ν ≤ ν := (Nat.div_le_self ..).trans ν.sqrt_le_self

/-- The margin exceeds every factor polylog(N), once `N` is large. -/
theorem eventually_le_margin {n : ℕ → ℕ} (h : Polylog n) : ∀ᶠ ν in atTop, n ν ≤ 2 ^ margin ν := by
  obtain ⟨c, le⟩ := h
  obtain ⟨t₀, large⟩ : ∃ t₀ : ℕ, ∀ t ≥ t₀, ((16 * t + 16) * (16 * t + 16) + 2) ^ c ≤ 2 ^ t := by growth
  filter_upwards [eventually_ge_atTop (16 * t₀ * (16 * t₀))] with ν hν
  have := Nat.le_sqrt.2 hν
  have root : ν.sqrt + 1 ≤ 16 * margin ν + 16 := by unfold margin; omega
  refine le_trans ?_ (large (margin ν) (by unfold margin; omega))
  exact (le ν).trans ((Nat.one_mul _).trans_le
    (Nat.pow_le_pow_left (Nat.add_le_add_right (ν.lt_succ_sqrt.le.trans (Nat.mul_le_mul root root)) 2) c))

/-- A factor below the margin adds at most the margin to an exponent. -/
theorem absorb_margin {ν n : ℕ} (e : ℕ) (h : 2 * n ≤ 2 ^ margin ν) : (2 ^ e + 1) * n ≤ 2 ^ (e + margin ν) :=
  calc (2 ^ e + 1) * n ≤ 2 ^ e * 2 * n := Nat.mul_le_mul_right _ (by have := Nat.two_pow_pos e; omega)
    _ ≤ _ := by rw [Nat.mul_assoc, Nat.pow_add]; exact Nat.mul_le_mul_left _ h

theorem eventually_mul_sqrt_le (C : ℕ) : ∀ᶠ ν : ℕ in atTop, C * (ν.sqrt + 1) ≤ ν := by
  filter_upwards [eventually_ge_atTop ((C + 1) * (C + 1))] with ν large
  have := Nat.le_sqrt.2 large
  linarith [ν.sqrt_le, Nat.mul_le_mul_right ν.sqrt this]

/-- The verifier has size `2 ^ m · N²`, and checks systems on stacks of `2 ^ μ` matrices. Both depend on `ν = log N`.
One margin pays for the logarithmic factors of the verifier, and another for the look-up tables of its transcript. -/
structure Dimensions where
  (m μ : ℕ → ℕ)
  m_known : Accessible m
  μ_known : Accessible μ
  μ_small : Logarithmic μ
  room : ∀ ν, m ν + 2 * margin ν ≤ μ ν

theorem Dimensions.m_small (d : Dimensions) : Logarithmic d.m :=
  d.μ_small.imp fun _ le ν => by have := le ν; have := d.room ν; omega

/-- A stack has room for `n` arrays as large as the verifier, if `n` is below the margin. -/
theorem Dimensions.segments_fit (d : Dimensions) {ν n : ℕ} (le : n ≤ 2 ^ margin ν) :
    n * 2 ^ (d.m ν + margin ν) ≤ 2 ^ d.μ ν :=
  (Nat.mul_le_mul_right _ le).trans (Nat.pow_add .. ▸ Nat.pow_le_pow_right Nat.two_pos (by have := d.room ν; omega))

/-- What the tactic `checkable` needs to know about the systems. -/
theorem Dimensions.facts (d : Dimensions) : Accessible d.μ ∧ Logarithmic d.μ ∧ Logarithmic margin :=
  ⟨d.μ_known, d.μ_small, 1, fun ν => by have := margin_le ν; simp; omega⟩

end RigidMatrices
