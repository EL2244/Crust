import NumberPartitioning.Statements
import NumberPartitioning.Scheme.Correctness
import NumberPartitioning.Implementation
import NumberPartitioning.Solver
import NumberPartitioning.Partition
import NumberPartitioning.WorstCase
import NumberPartitioning.Balancing
import NumberPartitioning.Security
import NumberPartitioning.Parameters.Degree

/-!
# Public-key encryption from number partitioning

Differencing cancels `m` bits with `2 ^ Θ(√m)` numbers. An adversary of size `B` against the scheme lets us cancel `m / 2`
bits with only `B ^ 35` numbers, provided that the noise is so wide that `m ^ k ≤ B`. For `B = 2 ^ ℓ` and `m = a ℓ²`, the
parties can cope with that much noise by sending polynomially many copies, however large the constant `a` is. So an adversary
beats differencing by any constant factor we choose.

Four more statements are proved elsewhere: `scheme_is_efficient` in `Implementation`, `both_schemes_are_efficient` in
`Security`, `random_lists_suffice` in `WorstCase`, and `degree_is_enormous` in `Parameters.Degree`.
-/

namespace NumberPartitioning
open Filter Real

/-! ## The scheme -/

theorem noise_is_a_distribution : NoiseIsADistribution := Parameters.mass_noise

theorem scheme_is_correct : SchemeIsCorrect := fun P => ⟨P.scheme_correct, fun _ rounding => rounding.correct⟩

/-! ## Random lists -/

/-- **Theorem 4.2.** An adversary gives a solver, and a solver gives a partition. -/
theorem adversary_gives_partition : AdversaryGivesPartition := by
  obtain ⟨a, to_solver⟩ := solver_from_adversary
  obtain ⟨c, to_partition⟩ := building_the_partition a
  refine ⟨c, fun P E B N rounding lower upper broken long short => ?_⟩
  have range : P.InRange B := .of_rpow lower upper
  obtain ⟨q, N₀, few, solver⟩ := to_solver P E B range rounding broken
  exact to_partition (solver.mono range.half_bits_le le_rfl) range.toModerate few long short

/-- If it is hard to cancel `m / 2` bits among `N = B ^ 35` numbers, then no circuit of size `B = 2 ^ ℓ` breaks the
scheme. -/
theorem unbroken_of_partitioning {g : ℕ → ℝ} (hard : PartitioningIsHard g) :
    ∀ᶠ ℓ : ℕ in atTop, ∀ m : ℕ, m ≤ ℓ ^ 3 → g (2 ^ (35 * ℓ)) ≤ m / 2 → Unbroken m ℓ := by
  obtain ⟨c, reduction⟩ := adversary_gives_partition
  filter_upwards [hard.at_powers (e := 35) (by norm_num) c] with ℓ cannot
  rintro _ small bits P E rfl range rounding broken
  refine cannot P.m (by have := P.m_large; omega) small bits ?_
  exact reduction P E (2 ^ ℓ) _ rounding (max_le range.R_le range.pow_le) range.le_rpow broken (pow_mul' 2 35 ℓ).ge
    (by simpa only [one_mul, pow_mul'] using range.mul_pow_le 1 35)

/-- In part (a), `m / 2 = C log² N`. -/
theorem scheme_of_part_a : SchemeOfPartA := by
  refine fun C one_le hard => secure_for_part_a (by omega) ?_
  filter_upwards [unbroken_of_partitioning hard, eventually_ge_atTop (2450 * C)] with ℓ unbroken large
  refine unbroken _ ((Nat.mul_le_mul_right _ large).trans (pow_succ' ℓ 2).ge) (le_of_eq ?_)
  rw [Nat.cast_pow, Nat.cast_ofNat, logb_two_two_pow]
  push_cast
  ring

/-- In part (b), `m / 2` exceeds `g(N)` when `N` is any polynomial in the security parameter. -/
theorem scheme_of_part_b : SchemeOfPartB := by
  refine fun g slow hard => secure_for_part_b fun c hc => ?_
  filter_upwards [(tendsto_id.const_mul_atTop' hc).eventually (unbroken_of_partitioning hard),
    le_half_lengthForPartB slow (c := 35 * c) (by omega)] with L unbroken bits
  exact unbroken _ ((lengthForPartB_le L).trans (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left L hc) 3))
    (mul_assoc 35 c L ▸ bits)

/-- **Theorem 4.2(a).** The assumption becomes weaker as `C` grows, so `C` may be taken to be a positive integer. -/
theorem encryption_from_partitioning : EncryptionFromPartitioning := by
  intro C hard
  obtain ⟨C', le⟩ := exists_nat_ge (max 1 C)
  have one_le : 1 ≤ C' := Nat.one_le_cast.1 (le_of_max_le_left le)
  exact encryption_for_part_a (by omega)
    (scheme_of_part_a C' one_le (hard.mono fun N => mul_le_mul_of_nonneg_right (le_of_max_le_right le) (sq_nonneg _)))

/-- **Theorem 4.2(b).** -/
theorem encryption_from_weaker_partitioning : EncryptionFromWeakerPartitioning :=
  fun g slow hard => encryption_for_part_b (scheme_of_part_b g slow hard)

/-! ## All lists -/

/-- **Theorem 6.1, last claim.** An adversary gives a solver, and a solver balances every list. -/
theorem encryption_from_balancing : EncryptionFromBalancing := by
  intro lattices C hard
  obtain ⟨C', le⟩ := exists_nat_ge (max 1 C)
  have one_le : 1 ≤ C' := Nat.one_le_cast.1 (le_of_max_le_left le)
  obtain ⟨a, to_solver⟩ := solver_from_adversary
  obtain ⟨e, c, he, to_balancing⟩ := balancing_from_solver random_lists_suffice lattices a one_le
  have ratio : 1 ≤ 2 * C' * e ^ 2 := Nat.mul_pos (by omega) (Nat.pow_pos he)
  refine encryption_for_part_a ratio (secure_for_part_a ratio ?_)
  filter_upwards [hard.at_powers (le_of_max_le_right le) he c, to_balancing, eventually_ge_atTop (2 * C' * e ^ 2)]
    with ℓ cannot to_balancing large P E length range rounding broken
  obtain ⟨q, N₀, few, solver⟩ := to_solver P E _ range rounding broken
  exact cannot P.m (NeZero.pos P.m) (length.trans_le ((Nat.mul_le_mul_right _ large).trans (pow_succ' ℓ 2).ge))
    (to_balancing (length.trans (by ring)) few (solver.mono range.half_bits_le le_rfl))

end NumberPartitioning
