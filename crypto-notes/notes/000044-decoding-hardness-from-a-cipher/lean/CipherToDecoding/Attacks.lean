import CipherToDecoding.Attacks.Cubes
import CipherToDecoding.Attacks.KnownPairs
import CipherToDecoding.Cipher.Family
import CipherToDecoding.Statements

/-!
# What the attacks cost

The attacks of Section 16 are carried out at one block length in `Attacks/KnownPairs.lean` and `Attacks/Cubes.lean`.
This file chooses their parameters for `y log n + O(1)` rounds.
-/

noncomputable section
namespace CipherToDecoding
open Attacks Complexity Cryptography Filter

/-- If `a + b = y`, the rounds can be split with degrees at most `n ^ a` and `O(n ^ b)` from the two ends. -/
theorem Family.exists_split {y a b : ℝ} (E : Family y) (ha : 0 ≤ a) (hb : 0 ≤ b) (sum : a + b = y) :
    ∃ K : ℝ, 0 < K ∧ ∀ i, ∃ R₁ R₂, R₁ + R₂ = (E.member i).rounds ∧
      2 ^ R₁ ≤ ⌊((E.member i).n : ℝ) ^ a⌋₊ ∧ 2 ^ R₂ ≤ ⌊K * ((E.member i).n : ℝ) ^ b⌋₊ := by
  obtain ⟨C, pos, bounds⟩ := E.exists_degree_bounds
  refine ⟨2 * (C + 1), by linarith, fun i => ?_⟩
  have one : (1 : ℝ) ≤ (E.member i).n := by exact_mod_cast NeZero.pos (E.member i).n
  obtain ⟨R₁, R₂, split, h₁, h₂⟩ := CipherToDecoding.exists_split (E.member i).rounds (Real.one_le_rpow one ha)
    (one_le_mul_of_one_le_of_one_le (a := C + 1) (by linarith) (Real.one_le_rpow one hb)) (by
      rw [mul_left_comm, ← Real.rpow_add (by linarith), sum]
      exact (bounds i).1.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
  exact ⟨R₁, R₂, split, Nat.le_floor (by push_cast; exact h₁), Nat.le_floor (by push_cast; linarith)⟩

namespace Attacks
variable {y α β : ℝ}

theorem pow_le_two_pow (n : ℕ) {d b : ℕ} (h : (Nat.log 2 n + 1) * d ≤ b) : (n + 1) ^ d ≤ 2 ^ b :=
  (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self one_lt_two n) d).trans
    ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right two_pos h))

theorem two_pow_le_subexp {k n : ℕ} (h : k ≤ (n : ℝ) ^ α) : 2 ^ k ≤ subexp α n := Nat.le_floor <| by
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two h

/-- The cost of Lemma 16.1, with `2 ^ a` guesses and all sizes at most `2 ^ b`. -/
theorem BrokenByElimination.distinguishable {E : Cipher} {a b : ℕ} (h : BrokenByElimination E a (2 ^ b)) (le : α ≤ β)
    (guesses : 2 * a ≤ (E.n : ℝ) ^ β) (sizes : 20 * b + 38 ≤ (E.n : ℝ) ^ α) :
    Distinguishable E (subexp α E.n) (subexp β E.n) := by
  have more : (E.n : ℝ) ^ α ≤ (E.n : ℝ) ^ β := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast NeZero.pos E.n) le
  have nonneg : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  refine Distinguishable.mono h (le_trans ?_ (two_pow_le_subexp (k := 3 + b * 2) (by push_cast; linarith)))
    (le_trans ?_ (two_pow_le_subexp (k := a + (19 + b * 2 * 5)) (by push_cast; linarith)))
  · rw [pow_add 2 3, pow_mul]
    exact Nat.mul_le_mul_right _ (by norm_num)
  · rw [pow_add 2 a, pow_add 2 19, pow_mul, pow_mul, mul_pow, ← mul_assoc 30]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by norm_num))

/-- With few rounds, interpolate the whole cipher. -/
theorem eventually_by_interpolation (E : Family y) (pos : 0 < α) (le : α ≤ β) (few : y < α) :
    ∀ᶠ i in atTop, Distinguishable (E.member i) (subexp α (E.member i).n) (subexp β (E.member i).n) := by
  obtain ⟨α₀, y_lt, α₀_pos, below⟩ : ∃ α₀, y < α₀ ∧ 0 < α₀ ∧ α₀ < α := by
    simpa only [max_lt_iff, and_assoc] using exists_between (max_lt few pos)
  obtain ⟨C, -, bounds⟩ := E.exists_degree_bounds
  have large : ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ y ≤ (n : ℝ) ^ α₀ ∧
      20 * ((Nat.log 2 n + 1) * (⌊(n : ℝ) ^ α₀⌋₊ * 2) : ℕ) + 38 ≤ (n : ℝ) ^ α := by
    growth
  filter_upwards [E.tendsto_n.eventually large] with i ⟨degree, sizes⟩
  have rounds : 2 ^ (E.member i).rounds ≤ ⌊((E.member i).n : ℝ) ^ α₀⌋₊ :=
    Nat.le_floor (by push_cast; exact (bounds i).1.trans degree)
  have monomials := pow_le_two_pow (E.member i).n (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right 2 rounds))
  have square := Nat.pow_le_pow_right (Nat.succ_pos (E.member i).n)
    (Nat.le_mul_of_pos_left 2 (Nat.two_pow_pos (E.member i).rounds))
  have length : (E.member i).n + 7 ≤ ((E.member i).n + 1) ^ 2 := by
    linarith [(E.member i).three_le, Nat.le_mul_self (E.member i).n]
  exact (broken_by_interpolation monomials (length.trans (square.trans monomials))).distinguishable le
    (by rw [Nat.cast_zero, mul_zero]; positivity) sizes

/-- The parameters of the other attack are `d_P ≈ n ^ α`, `d_C ≈ n ^ (y - α)`, `g ≈ n ^ (2 α - y)` and `ℓ = log n + 3`.
Both sides of the relation then have about `2 ^ n ^ α` terms, and about `n ^ (1 + y - 2 α)` bits are marked. -/
theorem eventually_parameters {α₁ β₁ K : ℝ} (K_pos : 0 < K) (low : y < 2 * α) (high : α < y) (α_lt : α < α₁)
    (α₁_lt : α₁ < 1) (β_gt : 1 + y - 2 * α < β₁) : ∀ᶠ n : ℕ in atTop,
    (Nat.log 2 n + 1) * ⌊(n : ℝ) ^ α⌋₊ ≤ ⌊(n : ℝ) ^ α₁⌋₊ ∧
    (Nat.log 2 n + 1 + (⌈(n : ℝ) ^ (2 * α - y)⌉₊ + 2 * (Nat.log 2 n + 3))) * ⌊K * (n : ℝ) ^ (y - α)⌋₊ ≤
      ⌊(n : ℝ) ^ α₁⌋₊ ∧
    (n / ⌈(n : ℝ) ^ (2 * α - y)⌉₊ + 1) * (2 * (Nat.log 2 n + 3) + 3) ≤ ⌊(n : ℝ) ^ β₁⌋₊ := by
  growth

/-- With more rounds, guess the marked bits. -/
theorem eventually_by_guessing (E : Family y) (le : α ≤ β) (β_lt : β < 1) (many : α ≤ y) (broken : y < 2 * α + β - 1) :
    ∀ᶠ i in atTop, Distinguishable (E.member i) (subexp α (E.member i).n) (subexp β (E.member i).n) := by
  obtain ⟨α₀, α₀_gt, α₀_lt⟩ := exists_between (by linarith : (1 + y - β) / 2 < α)
  obtain ⟨α₁, α₁_gt, α₁_lt⟩ := exists_between α₀_lt
  obtain ⟨β₁, β₁_gt, β₁_lt⟩ := exists_between (by linarith : 1 + y - 2 * α₀ < β)
  obtain ⟨K, K_pos, splits⟩ := E.exists_split (a := α₀) (b := y - α₀) (by linarith) (by linarith) (by ring)
  have parameters := eventually_parameters K_pos (by linarith) (by linarith) α₁_gt (by linarith) β₁_gt
  have large : ∀ᶠ n : ℕ in atTop, 2 * (Nat.log 2 n + 3) ≤ n ∧ ⌊(n : ℝ) ^ β₁⌋₊ + 7 ≤ n ∧
      Nat.log 2 n + 1 + 1 ≤ ⌊(n : ℝ) ^ α₁⌋₊ ∧ 2 * ⌊(n : ℝ) ^ β₁⌋₊ ≤ (n : ℝ) ^ β ∧
      20 * ⌊(n : ℝ) ^ α₁⌋₊ + 38 ≤ (n : ℝ) ^ α := by
    have : 0 < α₁ := by linarith
    have : 0 < β₁ := by linarith
    clear parameters splits
    growth
  filter_upwards [E.tendsto_n.eventually parameters, E.tendsto_n.eventually large]
    with i ⟨monomials, windows, marked⟩ ⟨fits, few, length, guesses, sizes⟩
  obtain ⟨R₁, R₂, split, h₁, h₂⟩ := splits i
  have next : (E.member i).n < 2 ^ (Nat.log 2 (E.member i).n + 1) := Nat.lt_pow_succ_log_self one_lt_two _
  refine (broken_by_guessing split
    (Nat.ceil_pos.2 (Real.rpow_pos_of_pos (Nat.cast_pos.2 (NeZero.pos (E.member i).n)) _))
    fits ?_ marked (pow_le_two_pow _ ((Nat.mul_le_mul_left _ h₁).trans monomials)) ?_ ?_).distinguishable
    le guesses sizes
  · rw [pow_add] at next ⊢
    omega
  · refine le_trans ?_ (Nat.pow_le_pow_right two_pos ((Nat.mul_le_mul_left _ h₂).trans windows))
    rw [pow_mul, pow_add 2 (Nat.log 2 (E.member i).n + 1)]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ next.le) _
  · refine le_trans ?_ (Nat.pow_le_pow_right two_pos length)
    rw [pow_succ]
    omega

end Attacks

/-- **Corollary 16.3(a).** -/
theorem known_pairs_can_be_distinguished : KnownPairsCanBeDistinguished := fun y α _ E pos le lt broken =>
  (lt_or_ge y α).elim (eventually_by_interpolation E pos le) fun many =>
    eventually_by_guessing E le lt many ((lt_max_iff.1 broken).resolve_left many.not_gt)

/-- **Proposition 16.4.** Split the rounds evenly. -/
theorem chosen_ciphertexts_distinguish : ChosenCiphertextsDistinguish := by
  rintro y E ⟨y_pos, y_lt⟩
  obtain ⟨K, K_pos, splits⟩ := E.exists_split (a := y / 2) (b := y / 2) (by linarith) (by linarith) (by ring)
  have large : ∀ᶠ n : ℕ in atTop, ⌊K * (n : ℝ) ^ (y / 2)⌋₊ ≤ (Nat.log 2 n + 1) * ⌊(n : ℝ) ^ (y / 2)⌋₊ ∧
      8 * ((Nat.log 2 n + 1) * ⌊(n : ℝ) ^ (y / 2)⌋₊ + 1) ≤ n ∧
      ((Nat.log 2 n + 1) * ⌊(n : ℝ) ^ (y / 2)⌋₊ + 1) * (2 * (Nat.log 2 n + 1) + 1) +
        6 * ((Nat.log 2 n + 1) * ⌊(n : ℝ) ^ (y / 2)⌋₊) + 8 ≤ n ∧
      (10 * ((Nat.log 2 n + 1) * ⌊(n : ℝ) ^ (y / 2)⌋₊) + 15 : ℕ) ≤ 11 * (n : ℝ) ^ (y / 2) * Real.logb 2 n := by
    growth
  refine ⟨11, ?_⟩
  filter_upwards [E.tendsto_n.eventually large] with i ⟨degree, long, fits, cost⟩
  obtain ⟨R₁, R₂, split, h₁, h₂⟩ := splits i
  have next := Nat.lt_pow_succ_log_self one_lt_two (E.member i).n
  obtain ⟨q, C, D, size, circuit, small, advantage⟩ := exists_cube_distinguisher split
    (by rw [pow_mul]; exact (Nat.pow_le_pow_right (Nat.succ_pos _) h₁).trans (Nat.pow_le_pow_left next _))
    (h₂.trans degree) (long.trans next.le) fits
  refine ⟨q, C, D, size, circuit, le_trans ?_ (Real.rpow_le_rpow_of_exponent_le one_le_two cost), advantage⟩
  rw [Real.rpow_natCast]
  exact_mod_cast small

end CipherToDecoding
