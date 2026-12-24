import RandomWiring.Algorithms
import RandomWiring.Depth
import RandomWiring.Obstruction.Defs
import Shared.Complexity.Math.Sizes
import Shared.LinearAlgebra.Limits

/-! # Matching the length of the hint problem with the block length -/

namespace RandomWiring
open Complexity Cryptography Filter

theorem pow_le_two_pow_of_log {n c y : ℕ} (pos : 1 ≤ Nat.log 2 n) (le : 2 * c * Nat.log 2 n ≤ y) : n ^ c ≤ 2 ^ y :=
  (pow_le_two_pow_mul_log le_rfl pos).trans (Nat.pow_le_pow_right two_pos le)

/-- If `y` is easy, then a formula of depth `O(log y)` and a solver cope with circuits of size `2 ^ y`, for all block
lengths whose logarithm is well between `log y` and `y`. -/
theorem notices_of_easy (F : Type) [Words F] {δ : ℝ} (δ_pos : 0 < δ) (noProperty : ¬NaturalPropertiesExist) (γ : ℕ) :
    ∃ c, ∀ᶠ y in atTop, Easy γ y → ∀ n, c * Nat.log 2 y ≤ Nat.log 2 n → c * Nat.log 2 n ≤ y →
      ∀ d, Notices F δ n (c * Nat.log 2 y) d (2 ^ y) := by
  obtain ⟨D, formulas⟩ := pseudorandom_formulas noProperty 2
  obtain ⟨μ₀, formulas⟩ := eventually_atTop.1 formulas
  obtain ⟨C, recovery⟩ := recovery_of_solver F δ_pos
  obtain ⟨n₀, recovery⟩ := eventually_atTop.1 recovery
  refine ⟨D * (2 * γ + 5) + (2 * γ + 5) + 2 * C, ?_⟩
  filter_upwards [(Nat.tendsto_log_atTop one_lt_two).eventually_ge_atTop (μ₀ + n₀ + 1)] with y large easy n low high d
  -- The formula has `μ = 2 ^ m ≥ 6 y ^ (γ + 1)` inputs.
  obtain ⟨m, m_eq⟩ : ∃ m, m = (2 * γ + 5) * Nat.log 2 y := ⟨_, rfl⟩
  have split : (D * (2 * γ + 5) + (2 * γ + 5) + 2 * C) * Nat.log 2 y = D * m + m + 2 * C * Nat.log 2 y := by
    rw [m_eq]; ring
  have m_large : 2 * (γ + 1) * Nat.log 2 y + 3 * Nat.log 2 y = m := by rw [m_eq]; ring
  have := Nat.lt_two_pow_self (n := m)
  have := Nat.log_le_self 2 n
  have := Nat.log_le_self 2 y
  obtain ⟨Ψ, shallow, random⟩ := formulas (2 ^ m) (by omega)
  rw [Nat.log_pow one_lt_two] at shallow
  refine ⟨2 ^ m, by omega, by omega, Nat.pow_le_pow_right two_pos (by omega),
    recovery n (by omega) _ _ d _ (2 ^ y ^ (γ + 1)) (Nat.pow_le_of_le_log (by omega) (by omega))
      (pow_le_two_pow_of_log (by omega) ((Nat.mul_le_mul_right _ (Nat.le_add_left _ _)).trans high))
      (Nat.pow_le_pow_right two_pos (Nat.le_self_pow (by omega) y)) ?_
      ⟨Ψ, fun ψ mem => (shallow ψ mem).mono (by omega), random⟩
      (HintSolved.mono easy (Nat.pow_pos two_pos)
        (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right (by omega) (Nat.le_succ γ))))⟩
  rw [← pow_mul]
  refine Nat.pow_le_pow_right two_pos ?_
  calc y ^ (γ + 1) * 6 ≤ 2 ^ (2 * (γ + 1) * Nat.log 2 y) * 2 ^ 3 :=
        Nat.mul_le_mul (pow_le_two_pow_of_log (by omega) le_rfl) (by norm_num)
    _ ≤ 2 ^ m := by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)

/-- The four inequalities after (15.2), with `u = log y`, `v = log y'` and `k = log n`. They hold if `k` is about
`v + u ^ (3/2)`. -/
theorem exists_scale (c B : ℕ) : ∃ C, 2 ≤ C ∧ ∀ u v y, 1 ≤ u → C * u ≤ v → C * v ≤ y → C * u ^ 2 ≤ y →
    ∃ x ≥ v, ∀ k, x ≤ k → k ≤ B * x → c * v ≤ k ∧ c * u ^ 3 ≤ k ^ 2 ∧ c * k ^ 2 ≤ v ^ 3 ∧ c * k ≤ y := by
  obtain ⟨A, A_eq⟩ : ∃ A, A = B * (c + 1) := ⟨_, rfl⟩
  obtain ⟨C, two_le, quadratic, linear⟩ : ∃ C, 2 ≤ C ∧ 16 * (c * A ^ 2) ≤ C ∧ 4 * (c * A) ≤ C :=
    ⟨2 + 16 * (c * A ^ 2) + 4 * (c * A), by omega⟩
  refine ⟨C, two_le, fun u v y u_pos u_le v_le sq_le => ?_⟩
  obtain ⟨w, low, high, crude⟩ : ∃ w, u ^ 3 ≤ w ^ 2 ∧ w ^ 2 ≤ 4 * u ^ 3 ∧ w ≤ 2 * u ^ 2 := by
    have low : u ≤ (u.sqrt + 1) * (u.sqrt + 1) := (Nat.lt_succ_sqrt u).le
    have high : (u.sqrt + 1) * (u.sqrt + 1) ≤ 4 * u := by nlinarith [Nat.sqrt_le u, Nat.sqrt_le_self u]
    exact ⟨u * (u.sqrt + 1), by linarith [Nat.mul_le_mul_left (u ^ 2) low],
      by linarith [Nat.mul_le_mul_left (u ^ 2) high], by nlinarith [Nat.sqrt_le_self u]⟩
  refine ⟨(c + 1) * (v + w), (Nat.le_add_right v w).trans (Nat.le_mul_of_pos_left _ c.succ_pos), fun k le_k k_le => ?_⟩
  rw [← mul_assoc, ← A_eq] at k_le
  refine ⟨(Nat.mul_le_mul c.le_succ (Nat.le_add_right v w)).trans le_k, ?_, ?_, ?_⟩
  · calc c * u ^ 3 ≤ (c + 1) ^ 2 * (v + w) ^ 2 :=
          Nat.mul_le_mul (c.le_succ.trans (Nat.le_self_pow two_ne_zero _))
            (low.trans (Nat.pow_le_pow_left (by omega) 2))
      _ ≤ k ^ 2 := by rw [← mul_pow]; exact Nat.pow_le_pow_left le_k 2
  · have C_le : C ≤ v := (Nat.le_mul_of_pos_right C u_pos).trans u_le
    have u_le_v : u ≤ v := (Nat.le_mul_of_pos_left u (by omega)).trans u_le
    have square : (v + w) ^ 2 ≤ 8 * (v ^ 2 + u ^ 3) := add_sq_le.trans (by omega)
    refine Nat.le_of_mul_le_mul_left ?_ two_pos
    calc 2 * (c * k ^ 2) ≤ 2 * (c * (A ^ 2 * (8 * (v ^ 2 + u ^ 3)))) := by grw [k_le, mul_pow, square]
      _ = 16 * (c * A ^ 2) * v ^ 2 + 16 * (c * A ^ 2) * u * u ^ 2 := by ring
      _ ≤ v * v ^ 2 + v * v ^ 2 := by grw [quadratic, u_le, C_le, u_le_v]
      _ = 2 * v ^ 3 := by ring
  · have := Nat.mul_le_mul_left c (k_le.trans (Nat.mul_le_mul_left A (Nat.add_le_add_left crude v)))
    have := Nat.mul_le_mul_right (v + 2 * u ^ 2) linear
    linarith [Nat.zero_le y]

end RandomWiring
