import NumberPartitioning.Statements
import NumberPartitioning.Scheme.Range
import NumberPartitioning.Parameters.Choice
import NumberPartitioning.Scheme.Correctness
import NumberPartitioning.Implementation.Strings
import NumberPartitioning.Background.UniformReals

/-!
# From one size to all large sizes (Section 5.6)

The reductions show that the scheme is unbroken at single sizes. This file connects such claims with the asymptotic
assumptions on one side, and with the existence of encryption on the other.
-/

namespace NumberPartitioning
open Complexity Cryptography Shared.Quantum Filter Parameters

/-- No circuit of size `B = 2 ^ ℓ` has advantage `1 / B` against the scheme with a modulus of `m` bits, for any `k` and `R`
in the range of Theorem 4.2. -/
def Unbroken (m ℓ : ℕ) : Prop :=
  ∀ (P : Parameters) (E : P.Scheme), P.m = m → P.InRange (2 ^ ℓ) → P.IsRounding E → ¬BrokenAtSize E (2 ^ ℓ)

/-! ## The assumptions at `N = B ^ e`

If `m ≤ ℓ³`, then `poly(m)` is `polylog N`. -/

/-- The assumption becomes weaker as `g` grows. -/
theorem PartitioningIsHard.mono {g g' : ℕ → ℝ} (hard : PartitioningIsHard g) (le : ∀ N, g N ≤ g' N) :
    PartitioningIsHard g' :=
  fun c => (hard c).mono fun N cannot can =>
    cannot (can.mono le_rfl le_rfl (Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg (le N))) le_rfl)

theorem pow_le_polylog {e ℓ m c d : ℕ} (he : 1 ≤ e) (pos : 1 ≤ m) (small : m ≤ ℓ ^ 3) (le : d ≤ c) :
    m ^ d ≤ Nat.log 2 (2 ^ (e * ℓ)) ^ (3 * c) := by
  rw [Nat.log_pow one_lt_two, pow_mul]
  exact (Nat.pow_le_pow_right pos le).trans
    (Nat.pow_le_pow_left (small.trans (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left ℓ he) 3)) c)

theorem PartitioningIsHard.at_powers {g : ℕ → ℝ} (hard : PartitioningIsHard g) {e : ℕ} (he : 1 ≤ e) (c : ℕ) :
    ∀ᶠ ℓ : ℕ in atTop, ∀ m : ℕ, 4 ≤ m → m ≤ ℓ ^ 3 → g (2 ^ (e * ℓ)) ≤ m / 2 →
      ¬CanPartition (2 ^ (e * ℓ)) (3 * m + 1) (2 ^ (e * ℓ) * m ^ c) (2 ^ (-(m / 2 : ℝ))) (1 - 1 / 2 ^ m) := by
  filter_upwards [(tendsto_two_pow_mul he).eventually (hard (3 * (c + 2)))] with ℓ cannot m large small bits can
  have digits : 3 * m + 1 ≤ m ^ 2 := by have := Nat.mul_le_mul_right m large; rw [sq]; omega
  have half : (1 : ℝ) / 2 ^ m ≤ 1 / 2 ^ 1 := one_div_pow_le_one_div_pow_of_le one_le_two (by omega)
  exact cannot (can.mono (digits.trans (pow_le_polylog he (by omega) small (by omega)))
    (Nat.mul_le_mul_left _ (pow_le_polylog he (by omega) small (by omega)))
    (Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg bits)) (by linarith))

theorem BalancingIsHard.at_powers {C : ℝ} (hard : BalancingIsHard C) {C' e : ℕ} (hC : C ≤ C') (he : 1 ≤ e) (c : ℕ) :
    ∀ᶠ ℓ : ℕ in atTop, ∀ m : ℕ, 1 ≤ m → m ≤ ℓ ^ 3 →
      ¬CanBalance (2 ^ (e * ℓ)) m (2 ^ (e * ℓ) * m ^ c) (1 / 2 ^ (C' * (e * ℓ) ^ 2)) (1 / 2) := by
  filter_upwards [(tendsto_two_pow_mul he).eventually (hard (3 * (c + 1)))] with ℓ cannot m pos small can
  refine cannot (can.mono ((pow_one m).ge.trans (pow_le_polylog he pos small (by omega)))
    (Nat.mul_le_mul_left _ (pow_le_polylog he pos small (by omega))) ?_ le_rfl)
  generalize e * ℓ = n
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_two_two_pow, ← Real.rpow_natCast 2 n, ← Real.rpow_mul zero_le_two, one_div,
    ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
  push_cast
  linarith [mul_le_mul_of_nonneg_right hC (sq_nonneg (n : ℝ))]

/-! ## The two choices of parameters -/

theorem Parameters.Fits.inRange {P : Parameters} {m ℓ ℓ' : ℕ} (fits : P.Fits m ℓ) (le : ℓ ≤ ℓ') (long : 100 * ℓ' ≤ m) :
    P.InRange (2 ^ ℓ') := .of_two_pow (fits.2.trans (Nat.pow_le_pow_right two_pos le)) (long.trans fits.1.ge)

theorem Unbroken.schemeIsSecure {P : Parameters} {m ℓ ℓ' S : ℕ} (unbroken : Unbroken m ℓ') (fits : P.Fits m ℓ) (le : ℓ ≤ ℓ')
    (long : 100 * ℓ' ≤ m) (pos : 0 < S) (small : S ≤ 2 ^ ℓ') : SchemeIsSecure m ℓ S (1 / S) := by
  refine ⟨⟨P, fits⟩, fun P E fits rounding D size => le_of_not_ge fun breaks => ?_⟩
  exact unbroken P E fits.1 (fits.inRange le long) rounding
    ⟨D, size.mono small, (one_div_le_one_div_of_le (Nat.cast_pos.2 pos) (Nat.cast_le.2 small)).trans breaks⟩

theorem long_enough_for_part_a {a : ℕ} (ha : 1 ≤ a) : ∀ᶠ ℓ : ℕ in atTop, 100 * ℓ ≤ a * ℓ ^ 2 :=
  (eventually_ge_atTop 100).mono fun ℓ large => (Nat.mul_le_mul_right ℓ large).trans (sq ℓ ▸ Nat.le_mul_of_pos_left _ ha)

/-- In part (a), `B = 2 ^ ℓ` and `m = a ℓ²`. -/
theorem secure_for_part_a {a : ℕ} (ha : 1 ≤ a) (unbroken : ∀ᶠ ℓ in atTop, Unbroken (a * ℓ ^ 2) ℓ) :
    AtSize (2 ^ ·) fun ℓ => SchemeIsSecure (a * ℓ ^ 2) ℓ := by
  obtain ⟨P, -, fits⟩ := parameters_for_part_a ha
  filter_upwards [fits, unbroken, long_enough_for_part_a ha] with ℓ fits unbroken long
  exact unbroken.schemeIsSecure fits le_rfl long (Nat.two_pow_pos ℓ) le_rfl

theorem long_enough_for_part_b (c : ℕ) : ∀ᶠ n : ℕ in atTop,
    100 * ((c + 1) * Nat.clog 2 n) ≤ lengthForPartB (Nat.clog 2 n) ∧ 0 < n ^ c ∧ n ^ c ≤ 2 ^ ((c + 1) * Nat.clog 2 n) := by
  filter_upwards [(Nat.tendsto_clog_atTop one_lt_two).eventually (mul_le_lengthForPartB (100 * (c + 1))),
    eventually_ge_atTop 1] with n long pos
  refine ⟨(mul_assoc ..).ge.trans long, Nat.pow_pos pos, ?_⟩
  rw [pow_mul']
  exact (Nat.pow_le_pow_right pos c.le_succ).trans (Nat.pow_le_pow_left (Nat.le_pow_clog one_lt_two n) _)

/-- In part (b), an adversary of polynomial size is covered by `B = 2 ^ (c L)` for some constant `c`. -/
theorem secure_for_part_b (unbroken : ∀ c, 1 ≤ c → ∀ᶠ L in atTop, Unbroken (lengthForPartB L) (c * L)) :
    Polynomially fun n => SchemeIsSecure (lengthForPartB (Nat.clog 2 n)) (Nat.clog 2 n) := by
  obtain ⟨P, -, fits⟩ := parameters_for_part_b
  intro c
  filter_upwards [fits, (Nat.tendsto_clog_atTop one_lt_two).eventually (unbroken (c + 1) c.succ_pos),
    long_enough_for_part_b c] with n fits unbroken ⟨long, pos, small⟩
  exact unbroken.schemeIsSecure fits (Nat.le_mul_of_pos_left _ c.succ_pos) long pos small

/-! ## The scheme as polynomial-time encryption -/

theorem Moderate.error_le {m B : ℕ} (sizes : Moderate m B) : Real.exp (-m) + 1 / 4 ^ m ≤ 1 / B := by
  have negligible := sizes.negligible 2 1
  rw [pow_one, Nat.cast_ofNat] at negligible
  have below {x : ℝ} (hx : 2 ≤ x) : 1 / x ^ m ≤ 1 / 2 ^ m :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ zero_le_two hx m)
  rw [Real.exp_neg, ← Real.exp_one_pow, ← one_div]
  linarith [below Real.exp_one_gt_two.le, below (x := 4) (by norm_num)]

/-- Parameters that can be computed in polynomial time give an efficient scheme on bit strings. Its error is small at every
size in the range of Theorem 4.2, and it inherits the security of the paper's scheme. -/
theorem scheme_for_parameters {P : ℕ → Parameters} (computable : PolyTime P) :
    ∃ (p s c : ℕ → ℕ) (E : ∀ n, Encryption (Str (p n)) (Str (s n)) F2 (Str (c n))), Encryption.IsEfficient E ∧
      ∀ {n m ℓ B S : ℕ}, (P n).Fits m ℓ → (P n).InRange B → 0 < S → S ≤ B → SchemeIsSecure m ℓ S (1 / S) →
        (E n).Correct (1 / S) ∧ QuantumSecure (E n) S (1 / S) := by
  obtain ⟨p, s, c, E, efficient, implements⟩ := scheme_on_strings P computable
  refine ⟨p, s, c, E, efficient, fun {n m ℓ B S} fits range pos small secure => ?_⟩
  obtain ⟨F, rounding, inherits_error, inherits_security⟩ := implements n range.R_le_two_pow
  have inverse : (1 / B : ℝ) ≤ 1 / S := one_div_le_one_div_of_le (Nat.cast_pos.2 pos) (Nat.cast_le.2 small)
  exact ⟨inherits_error _ fun β => (rounding.correct β).trans (range.error_le.trans inverse),
    inherits_security _ _ (secure.2 _ F fits rounding)⟩

/-- With the parameters of Section 5.6, the machines are given only the security parameter. -/
theorem both_schemes_are_efficient : BothSchemesAreEfficient := by
  refine ⟨fun C hC => ?_, ?_⟩
  · have ha : 1 ≤ 2450 * C := by omega
    obtain ⟨P, computable, fits⟩ := parameters_for_part_a ha
    obtain ⟨F, efficient, rounds⟩ := efficient_rounding P computable
    refine ⟨P, F, efficient, ?_⟩
    filter_upwards [fits, long_enough_for_part_a ha] with ℓ fits long
    exact ⟨fits, rounds ℓ (Fits.inRange fits le_rfl long).R_le_two_pow⟩
  · obtain ⟨P, computable, fits⟩ := parameters_for_part_b
    obtain ⟨F, efficient, rounds⟩ := efficient_rounding P computable
    refine ⟨P, F, efficient, ?_⟩
    filter_upwards [fits, long_enough_for_part_b 0] with n fits ⟨long, _⟩
    exact ⟨fits, rounds n (Fits.inRange fits (Nat.le_mul_of_pos_left _ (Nat.succ_pos 0)) long).R_le_two_pow⟩

/-- For `m = a ℓ²`, with any constant `a`, polynomially many copies suffice. -/
theorem encryption_for_part_a {a : ℕ} (ha : 1 ≤ a) (secure : AtSize (2 ^ ·) fun ℓ => SchemeIsSecure (a * ℓ ^ 2) ℓ) :
    PostQuantumEncryptionExists (AtSize (2 ^ ·)) := by
  obtain ⟨P, computable, fits⟩ := parameters_for_part_a ha
  obtain ⟨p, s, c, E, efficient, good⟩ := scheme_for_parameters computable
  refine ⟨p, s, c, E, efficient, ?_⟩
  filter_upwards [fits, secure, long_enough_for_part_a ha] with ℓ fits secure long
  exact good fits (Fits.inRange fits le_rfl long) (Nat.two_pow_pos ℓ) le_rfl secure

/-- With about `n` copies, the parties can afford `m` of order `log³ n / log log n`. -/
theorem encryption_for_part_b
    (secure : Polynomially fun n => SchemeIsSecure (lengthForPartB (Nat.clog 2 n)) (Nat.clog 2 n)) :
    PostQuantumEncryptionExists Polynomially := by
  obtain ⟨P, computable, fits⟩ := parameters_for_part_b
  obtain ⟨p, s, t, E, efficient, good⟩ := scheme_for_parameters computable
  refine ⟨p, s, t, E, efficient, fun c => ?_⟩
  filter_upwards [fits, secure c, long_enough_for_part_b c] with n fits secure ⟨long, pos, small⟩
  exact good fits (Fits.inRange fits (Nat.le_mul_of_pos_left _ c.succ_pos) long) pos small secure

end NumberPartitioning
