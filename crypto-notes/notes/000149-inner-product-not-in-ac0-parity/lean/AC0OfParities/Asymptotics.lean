import AC0OfParities.Basic
import Shared.LinearAlgebra.GrowthTactic

/-!
# What the three explicit bounds imply

Bound (a) limits the size of a circuit that is always right. Bound (c) limits the advantage of a circuit of polynomial size: then
the degree `w` is polylogarithmic, so `t` may be almost the cube root of `ν`.
-/

namespace AC0OfParities

open Filter

section
variable {Ω : Type} [Finite Ω] [Nonempty Ω] {A : Set (Ω → ZMod 2)} {f : Ω → ZMod 2} {ν ν' : ℝ} {ℓ h : ℕ}

/-- The bounds get weaker as `ν` gets smaller. -/
theorem Hard.mono (hard : Hard A f ν) (pos : 0 < ν') (le : ν' ≤ ν) : Hard A f ν' := by
  intro C ℓ h w hℓ hw hC
  obtain ⟨a, b, c⟩ := hard C ℓ h w hℓ hw hC
  refine ⟨a.trans (add_le_add le_rfl ?_), b.trans (add_le_add le_rfl ?_), fun t two ht => c t two (ht.trans le)⟩
  · exact div_le_div_of_nonneg_left w.cast_nonneg (Real.sqrt_pos.2 pos) (Real.sqrt_le_sqrt le)
  · exact one_div_pow_le_one_div_pow_of_le one_le_two (Nat.floor_le_floor (by gcongr))

/-- Bound (a) allows the advantage `1/2` only if `ν ≤ 16 w²`. -/
theorem le_of_half_le {w : ℝ} (half : 1 / 2 ≤ 1 / 4 + w / √ν) : ν ≤ 16 * w ^ 2 := by
  obtain nonpos | pos := le_or_gt ν 0
  · exact nonpos.trans (by positivity)
  have : 1 / 4 * √ν ≤ w := (le_div_iff₀ (Real.sqrt_pos.2 pos)).1 (by linarith)
  linarith [(Real.sqrt_le_iff.1 (by linarith : √ν ≤ 4 * w)).2]

/-- So this holds if the circuit computes `f`. -/
theorem Hard.le_of_hasCircuit (hard : Hard A f ν) (hℓ : 2 ≤ ℓ) (hf : HasCircuit A f (2 ^ ℓ) h) :
    ν ≤ 16 * (10 * ℓ ^ 2) ^ (2 * h) := by
  have bound := (hard f ℓ h _ (by omega) rfl hf).1
  have quarter : (1 : ℝ) / 2 ^ ℓ ≤ 1 / 2 ^ 2 := one_div_pow_le_one_div_pow_of_le one_le_two hℓ
  rw [advantage_self] at bound
  push_cast at bound
  rw [pow_mul']
  exact le_of_half_le (by linarith)

/-- Bound (b), when its two terms are balanced. -/
theorem Hard.advantage_le {C : Ω → ZMod 2} (hard : Hard A f ν) (hℓ : 1 ≤ ℓ) (hν : 100 * (10 * ℓ ^ 2) ^ (2 * h) * ℓ ≤ ν)
    (hC : HasCircuit A C (2 ^ ℓ) h) : advantage C f ≤ 2 / 2 ^ ℓ := by
  have pos : (0 : ℝ) < ℓ := Nat.cast_pos.2 hℓ
  rw [show (2 : ℝ) / 2 ^ ℓ = 1 / 2 ^ ℓ + 1 / 2 ^ ℓ by ring]
  refine (hard C ℓ h _ hℓ rfl hC).2.1.trans (add_le_add le_rfl (one_div_pow_le_one_div_pow_of_le one_le_two (Nat.le_floor ?_)))
  push_cast
  rwa [le_div_iff₀ (by positivity), ← pow_mul', mul_comm]

end

/-- For polynomial size we may take `ℓ = log² m`. -/
theorem eventually_size_le (k : ℕ) : ∀ᶠ m : ℕ in atTop, 2 ≤ Nat.log 2 m ^ 2 ∧ m ^ k ≤ 2 ^ Nat.log 2 m ^ 2 := by growth

/-- If `ν` is at least `m ^ α`, circuits of polynomial size have advantage at most `2 ^ (-m ^ (α/3 - o(1)))`. -/
theorem eventually_advantage_le (h k : ℕ) {α β : ℝ} (hα : 0 < α) (hβ : β < α / 3) : ∀ᶠ m : ℕ in atTop,
    ∀ {Ω : Type} [Finite Ω] [Nonempty Ω] {A : Set (Ω → ZMod 2)} {f : Ω → ZMod 2} {ν : ℝ}, Hard A f ν → (m : ℝ) ^ α ≤ ν →
      ∀ C, HasCircuit A C (m ^ k) h → advantage C f ≤ 2 ^ (-(m : ℝ) ^ β) := by
  obtain ⟨γ, above, below⟩ := exists_between (max_lt hβ (by linarith : 0 < α / 3))
  obtain ⟨hβγ, hγ⟩ := max_lt_iff.1 above
  -- Take `ℓ = log² m` and `t = m ^ γ` in bound (c).
  have allowed : ∀ᶠ m : ℕ in atTop,
      100 * (⌈(m : ℝ) ^ γ⌉₊ : ℝ) ^ 3 * (((10 * (Nat.log 2 m ^ 2) ^ 2) ^ h : ℕ) : ℝ) ^ 2 ≤ (m : ℝ) ^ α := by growth
  have small : ∀ᶠ m : ℕ in atTop, 2 * Real.exp (-(⌈(m : ℝ) ^ γ⌉₊ : ℝ) / 8) ≤ 2 ^ (-(m : ℝ) ^ β) := by growth
  filter_upwards [eventually_size_le k, allowed, small] with m size allowed small Ω _ _ A f ν hard hν C hC
  exact ((hard C _ h _ (by omega) rfl (hC.mono size.2 le_rfl)).2.2 _ size.1 (allowed.trans hν)).trans small

/-- By bound (a) alone, they do not compute the function. -/
theorem eventually_not_hasCircuit (h k : ℕ) {α : ℝ} (hα : 0 < α) : ∀ᶠ m : ℕ in atTop,
    ∀ {Ω : Type} [Finite Ω] [Nonempty Ω] {A : Set (Ω → ZMod 2)} {f : Ω → ZMod 2} {ν : ℝ}, Hard A f ν → (m : ℝ) ^ α ≤ ν →
      ¬HasCircuit A f (m ^ k) h := by
  have large : ∀ᶠ m : ℕ in atTop, 16 * (10 * ((Nat.log 2 m ^ 2 : ℕ) : ℝ) ^ 2) ^ (2 * h) < (m : ℝ) ^ α := by growth
  filter_upwards [eventually_size_le k, large] with m size large Ω _ _ A f ν hard hν hf
  exact large.not_ge (hν.trans (hard.le_of_hasCircuit size.1 (hf.mono size.2 le_rfl)))

end AC0OfParities
