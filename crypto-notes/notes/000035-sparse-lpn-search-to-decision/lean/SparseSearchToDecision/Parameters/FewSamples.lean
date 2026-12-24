import SparseSearchToDecision.Parameters.Polynomial

/-!
# From a distinguisher on `m` samples to a solver on `m n ^ γ` samples (Table 1 and Corollary 9.2)

Take `b = n ^ (γ / 2)` and `L = 4 t / γ`. An advantage well above `m² / n ^ t` survives the rejection of small covers,
so Theorems 6.1 and 7.1 apply. There is no upper bound on `m` to assume, because an advantage is at most 1.
-/

noncomputable section
namespace SparseSearchToDecision
open Complexity Cryptography Filter

variable {t : ℕ} {γ : ℝ}

/-- **Lemma 9.1(a)**, in the direction in which the paper states it. -/
theorem not_weak_of_advantage (k C : ℕ) (three : 3 ≤ t) (γ_pos : 0 < γ) (γ_le : γ ≤ 1) :
    ∃ C' : ℝ, ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (m : ℕ) (P : Predicate k) (D : Samples n m k → Law F2), n ≤ m →
      C' * m ^ 2 / n ^ t ≤ labelAdvantage (distinctTuples n m k) P D →
      Affordable C t n m (polynomialBase (γ / 2) n) ⌈4 * t / γ⌉₊ ((n : ℝ) ^ (2 * γ / 3)) (power n γ) ∧
        ¬Weak .distinct P t (polynomialBase (γ / 2) n) ⌈4 * t / γ⌉₊ D := by
  have t_pos : (0 : ℝ) < t := Nat.cast_pos.2 (by omega)
  have L_pos : 0 < ⌈4 * t / γ⌉₊ := Nat.ceil_pos.2 (by positivity)
  have enough : 4 * t ≤ ⌈4 * t / γ⌉₊ * γ := (div_le_iff₀ γ_pos).1 (Nat.le_ceil _)
  generalize ⌈4 * t / γ⌉₊ = L at L_pos enough
  have small : SmallExponent γ (γ / 2) := ⟨half_pos γ_pos, by linarith, le_rfl⟩
  obtain ⟨C', for_range, for_covers⟩ :
      ∃ C' : ℝ, C * L ^ (t + 2) ≤ C' ∧ 1 + coverConstant k t * (L + 1) ^ (t - 2) < C' :=
    ⟨max _ (_ + 1), le_max_left _ _, (lt_add_one _).trans_le (le_max_right _ _)⟩
  refine ⟨C', ?_⟩
  filter_upwards [small.affordable C t L_pos, eventually_ge_atTop (2 * k ^ 2)]
    with n affordable large _ m P D many advantage
  have n_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have m_pos : (0 : ℝ) < m := n_pos.trans_le (Nat.cast_le.2 many)
  constructor
  · have sparse := (div_le_one (pow_pos n_pos t)).1 (advantage.trans (labelAdvantage_le_one _))
    exact affordable m many (mod_cast (mul_le_mul_of_nonneg_right for_range (sq_nonneg (m : ℝ))).trans sparse)
  · intro weak
    have bound := advantage.trans (weak.advantage_le_pairs (by omega) large (by linarith))
    rw [pr_single_cover_distinct (by omega) large, add_zero, mul_div_assoc] at bound
    exact (mul_lt_mul_of_pos_right for_covers (by positivity)).not_ge bound

theorem solver_from_distinguisher : SolverFromDistinguisher := by
  intro k three
  obtain ⟨C, R, fast, succeeds⟩ := lpn_reduction k three
  refine ⟨R, fast, fun γ γ_pos γ_le => ?_⟩
  obtain ⟨C', parameters⟩ := not_weak_of_advantage k C three γ_pos γ_le
  refine ⟨C', ?_⟩
  filter_upwards [parameters] with n parameters _ m η D x many nonneg bias advantage
  obtain ⟨affordable, strong⟩ := parameters m _ D many advantage
  obtain ⟨lt_half, quiet⟩ := noise_bounds (NeZero.pos n) bias
  exact succeeds .distinct n m _ _ _ η D x affordable.inRange nonneg lt_half (not_lt.1 strong)
    (affordable.enough_samples le_rfl many le_rfl (by positivity) quiet)

theorem inverter_from_distinguisher : InverterFromDistinguisher := by
  intro k t P three resilient
  obtain ⟨C, reduction⟩ := exists_inverter_circuit three resilient 2
  refine ⟨C * (4 * t + 1), fun γ γ_pos γ_le => ?_⟩
  obtain ⟨C', parameters⟩ := not_weak_of_advantage k C three γ_pos γ_le
  refine ⟨C', ?_⟩
  have few : ∀ᶠ n in atTop, power n γ ≤ n ^ 2 := by growth
  filter_upwards [parameters, few] with n parameters few _ m s D many circuit advantage
  obtain ⟨affordable, strong⟩ := parameters m _ _ many advantage
  obtain ⟨inverter, small, succeeds⟩ :=
    reduction strong circuit affordable many le_rfl (Nat.mul_le_mul_left m few) (Real.rpow_nonneg n.cast_nonneg _)
  have short : ⌈4 * t / γ⌉₊ ≤ (4 * t + 1) / γ := by
    rw [add_div]
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 4 * t / γ), one_le_one_div γ_pos γ_le]
  have size : n ^ (C * ⌈4 * t / γ⌉₊) ≤ power n (C * (4 * t + 1) / γ) := Nat.le_floor <| by
    rw [Nat.cast_pow, ← Real.rpow_natCast, Nat.cast_mul, mul_div_assoc (C : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 (NeZero.pos n))
      (mul_le_mul_of_nonneg_left short C.cast_nonneg)
  exact ⟨inverter, small.mono (Nat.mul_le_mul_left _ size), succeeds⟩

end SparseSearchToDecision
