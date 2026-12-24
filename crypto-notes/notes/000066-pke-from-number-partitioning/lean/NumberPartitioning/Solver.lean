import NumberPartitioning.Secret
import NumberPartitioning.Solver.RegevStep
import NumberPartitioning.Solver.Pools
import NumberPartitioning.Solver.Halving
import NumberPartitioning.Background.Polynomial

/-!
# From an adversary to a solver (Sections 5.1 to 5.3)

| Step | What the circuit finds | Numbers used | Size, up to `poly(m)` |
|-|-|-|-|
| `finding_the_secret` | the secret, with probability `B ^ (-9)` | `n` | `B` |
| `short_solutions` | coefficients up to `k`, with probability `B ^ (-18)` | `n + 1` | `B` |
| `pools` | coefficients up to `k`, almost always | `5 m³` | `B ^ 19` |
| `repeated_halving` | coefficients 0 and ±1 | `(5 m³) ^ k ≤ B ^ 4` | `B ^ 23` |
-/

namespace NumberPartitioning
open Parameters

/-- This is why the noise has to be wide: the final list has length `(5 m³) ^ k`. -/
theorem Parameters.InRange.list_short {P : Parameters} {B M : ℕ} (range : P.InRange B) (short : M ≤ 5 * P.m ^ 3) :
    M ^ P.k ≤ B ^ 4 :=
  calc M ^ P.k ≤ (P.m * P.m ^ 3) ^ P.k :=
        Nat.pow_le_pow_left (short.trans (Nat.mul_le_mul_right _ (by have := P.m_large; omega))) _
    _ = (P.m ^ P.k) ^ 4 := by ring
    _ ≤ B ^ 4 := Nat.pow_le_pow_left range.pow_le 4

/-- The halvings multiply the chance of failure by at most the length of the final list, which leaves it tiny. -/
theorem Moderate.failure_small {m B N₀ : ℕ} (sizes : Moderate m B) (short : N₀ ≤ B ^ 4) (q : Modulus m) :
    (N₀ * ((m ^ 2 + 1) / 2 ^ m + 1 / q.val) : ℝ) ≤ 2 ^ (-(m / 2 : ℝ)) := by
  have inverse : (1 / q.val : ℝ) ≤ 2 / 2 ^ m := by
    rw [div_le_div_iff₀ (Nat.cast_pos.2 (NeZero.pos _)) (by positivity), one_mul]
    exact_mod_cast q.le_two_mul
  have count : N₀ * (m ^ 2 + 1 + 2) ≤ B ^ 7 := by
    have := Nat.pow_le_pow_left sizes.m_le 2
    have := Nat.pow_pos (n := 2) sizes.pos
    calc _ ≤ B ^ 4 * (4 * B ^ 2) := Nat.mul_le_mul short (by omega)
      _ = 4 * B ^ 6 := by ring
      _ ≤ B ^ 7 := sizes.mul_pow_le_pow 4 6
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl inverse) (Nat.cast_nonneg _)).trans ?_
  refine le_trans (le_of_eq ?_) (sizes.div_le_half_bits count)
  push_cast
  ring

/-- The later steps need only a chance of failure of `1 / 20`. -/
theorem Moderate.half_bits_le {m B : ℕ} (sizes : Moderate m B) : (2 : ℝ) ^ (-(m / 2 : ℝ)) ≤ 1 / 20 := by
  have large : (1000 : ℝ) ≤ m := by exact_mod_cast sizes.m_large
  refine (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : -(m / 2 : ℝ) ≤ -(5 : ℕ))).trans ?_
  rw [Real.rpow_neg zero_le_two, Real.rpow_natCast]
  norm_num

/-- **Equation (5.1).** An adversary of size `B` gives a solver of size `B ^ 23 poly(m)` that finds relations with
coefficients 0 and ±1 among at most `B ^ 4` uniform residues, except with probability `2 ^ (-m/2)`. -/
theorem solver_from_adversary : ∃ c : ℕ, ∀ (P : Parameters) (E : P.Scheme) (B : ℕ), P.InRange B → P.IsRounding E →
    BrokenAtSize E B →
      ∃ (q : Modulus P.m) (N₀ : ℕ), N₀ ≤ B ^ 4 ∧ HasSolver q N₀ 1 (2 ^ (-(P.m / 2 : ℝ))) (B ^ 23 * P.m ^ c) := by
  obtain ⟨c₁, find_secret⟩ := finding_the_secret
  obtain ⟨c₂, regev_step⟩ := short_solutions
  obtain ⟨c₃, use_pools⟩ := pools (c₁ + c₂)
  obtain ⟨c₄, halve⟩ := repeated_halving
  apply Exists.intro
  intro P E B range rounding broken
  have B_pos := range.pos
  have two := P.two_le_m
  -- Lemma 5.1: the secret can be found with probability B ^ (-9).
  obtain ⟨q, A, sizeA, recovers⟩ := find_secret P E B range rounding broken
  -- Lemma 5.2: solutions with coefficients up to k can be found with probability B ^ (-18).
  obtain ⟨S, sizeS, solves⟩ := regev_step P q A _ (Nat.mul_pos B_pos (Nat.pow_pos (by omega))) sizeA
  rw [mul_assoc, ← pow_add] at sizeS
  have often : 1 / (B : ℝ) ^ 18 ≤ solutionRate S :=
    le_trans (le_of_eq (by ring)) ((pow_le_pow_left₀ (by positivity) recovers 2).trans solves)
  -- Lemma 5.3: such relations can almost always be found, on a short list.
  obtain ⟨M, two_le, short, reliable⟩ := use_pools P B q S range sizeS often
  -- Lemma 5.4, log k times: the coefficients can be brought down to 0 and ±1.
  obtain ⟨j, hj⟩ := P.k_power
  have k_lt : P.k < q.val := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by norm_num)) (P.p_lt q)
  have signs := halve P.m q M j _ _ two q.lt.le two_le (hj ▸ P.k_le) (hj ▸ k_lt) (hj ▸ reliable) (M ^ P.k) (by rw [hj])
  refine ⟨q, M ^ P.k, range.list_short short, signs.mono (range.failure_small (range.list_short short) q) ?_⟩
  polynomial [range.list_short short]

end NumberPartitioning
