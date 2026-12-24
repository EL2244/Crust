import Mathlib

/-!
# Eve's parameters

The order of the choices matters (Section 6.2). First come the numbers of lookups, stages and rehearsals, which fix how many
encodings Eve can ever meet. Then the small tables are taken so large that no other encoding is likely to be guessed. The
length of her queries comes last, so that her hashes separate all that she meets.
-/

namespace OneWayActions

/-- The parameters of Eve's attack. -/
structure Parameters where
  /-- The total size of the parties' queries. -/
  q : ℕ
  /-- The number of lookups of the attack in the quotient. -/
  K : ℕ
  /-- The number of stages. -/
  J : ℕ
  /-- The precision of Eve's votes. -/
  κ : ℕ
  /-- The number of trials. -/
  k : ℕ
  /-- A bound on the number of positions in the small tables. -/
  Q : ℕ
  /-- A bound on the strings in a history, and on the lookups behind one trial. -/
  B : ℕ
  /-- The size to which Eve pads her votes. -/
  s : ℕ
  /-- Her hashes predict a vote of the parties except with probability `1 / r`. -/
  r : ℕ

namespace Parameters
variable (N : Parameters)

/-- The number of new strings that one query can bring. -/
def growth : ℕ := 3 * N.q + (1 + 2 * N.κ)

/-- The number of queries in one trial. -/
def trialLength : ℕ := N.J * (1 + 2 * N.κ) + N.q

/-- The number of queries before a trial. -/
def historyLength : ℕ := N.Q + N.k * N.trialLength

/-- The number of queries up to its end. -/
def totalLength : ℕ := N.historyLength + N.trialLength

/-- What the proof needs of the parameters. -/
structure Enough : Prop where
  stages : 0 < N.J
  trials : 0 < N.k
  precision : 4 ≤ N.κ
  /-- The whole history fits into one of Eve's votes. -/
  fits : N.totalLength * N.growth * (N.q + 1) ≤ N.s
  /-- A trial takes few lookups, although each of Eve's votes decodes her whole history. -/
  light : N.trialLength * (N.totalLength * N.growth) ≤ N.B
  /-- The error of the quotient lemma. -/
  quotient : 3 * N.q * (1 / N.r) + 2 * (N.B / N.s) ^ 2 + (N.B + 1) / (N.Q + 1) ^ 2 ≤ (0.01 : ℝ)
  /-- The probability that the attack touches an entry that the parties used and Eve lacks. -/
  stumble : 4 * N.q * (1 / N.J + 2 * (2 / N.κ * (N.K + 1))) ≤ (0.02 : ℝ)
  /-- The probability that it guesses a made-up encoding. -/
  luck : N.K * (1 / (16 * (N.Q + 1) ^ 2)) ≤ (0.01 : ℝ)

variable {N}

theorem Enough.trialLength_pos (enough : N.Enough) : 0 < N.trialLength :=
  Nat.add_pos_left (Nat.mul_pos enough.stages (by omega)) _

theorem Enough.q_lt_s (enough : N.Enough) : N.q < N.s :=
  (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.add_pos_right _ enough.trialLength_pos) (by rw [growth]; omega))).trans
    enough.fits

theorem Enough.strings_le (enough : N.Enough) : N.totalLength * N.growth ≤ N.B :=
  (Nat.le_mul_of_pos_left _ enough.trialLength_pos).trans enough.light

/-- All the parameters can be powers of one large number. -/
def powers (b : ℕ) : Parameters :=
  { q := b, K := b, J := b ^ 2, κ := b ^ 3, k := b, Q := b ^ 12, B := b ^ 23, s := b ^ 32, r := b ^ 2 }

variable {b : ℕ} (large : 10 ^ 4 ≤ b)
include large

/-- A lower power of `b` is negligible beside a higher one. -/
private theorem negligible (i j : ℕ) (lt : i < j := by norm_num) : 10 ^ 4 * b ^ i ≤ b ^ j :=
  (Nat.mul_le_mul_right _ large).trans ((pow_succ' b i).ge.trans (Nat.pow_le_pow_right (by omega) lt))

theorem growth_powers_le : (powers b).growth ≤ b ^ 4 := by
  simp only [growth, powers]
  linarith [negligible large 1 4, negligible large 3 4]

theorem trialLength_powers_le : (powers b).trialLength ≤ b ^ 6 := by
  simp only [trialLength, powers]
  linarith [negligible large 1 6, negligible large 2 6, negligible large 5 6]

theorem totalLength_powers_le : (powers b).totalLength ≤ b ^ 13 := by
  have trial := trialLength_powers_le large
  change b ^ 12 + b * (powers b).trialLength + (powers b).trialLength ≤ _
  linarith [Nat.mul_le_mul_left b trial, negligible large 12 13, negligible large 7 13, negligible large 6 13,
    Nat.zero_le (b ^ 13)]

/-- These powers meet all the conditions. -/
theorem enough_powers : (powers b).Enough := by
  have pos : 0 < b := by omega
  have large' : (10 ^ 4 : ℝ) ≤ b := by exact_mod_cast large
  have one : (1 : ℝ) ≤ b := by linarith
  have strings := Nat.mul_le_mul (totalLength_powers_le large) (growth_powers_le large)
  constructor
  case stages => exact pow_pos pos 2
  case trials => exact pos
  case precision => exact show 4 ≤ b ^ 3 by linarith [negligible large 1 3]
  case fits =>
    calc _ ≤ b ^ 13 * b ^ 4 * (b + 1) := Nat.mul_le_mul_right _ strings
      _ ≤ b ^ 32 := by linarith [negligible large 17 32, negligible large 18 32, Nat.zero_le (b ^ 32)]
  case light =>
    calc _ ≤ b ^ 6 * (b ^ 13 * b ^ 4) := Nat.mul_le_mul (trialLength_powers_le large) strings
      _ = b ^ 23 := by ring
  case quotient =>
    simp only [powers, Nat.cast_pow]
    calc _ ≤ 3 * b * (1 / b ^ 2) + 2 * (b ^ 23 / b ^ 32) ^ 2 + ((b : ℝ) ^ 23 + b ^ 23) / (b ^ 12) ^ 2 := by
          gcongr
          exacts [one_le_pow₀ one, by linarith]
      _ = 5 / b + 2 / b ^ 18 := by field_simp; ring
      _ ≤ 5 / 10 ^ 4 + 2 / (10 ^ 4) ^ 18 := by gcongr
      _ ≤ 0.01 := by norm_num
  case stumble =>
    simp only [powers, Nat.cast_pow]
    calc _ ≤ 4 * (b : ℝ) * (1 / b ^ 2 + 2 * (2 / b ^ 3 * (b + b))) := by gcongr
      _ = 36 / b := by field_simp; ring
      _ ≤ 36 / 10 ^ 4 := by gcongr
      _ ≤ 0.02 := by norm_num
  case luck =>
    simp only [powers, Nat.cast_pow]
    calc _ ≤ (b : ℝ) * (1 / (16 * (b ^ 12) ^ 2)) := by gcongr; linarith
      _ = 1 / (16 * b ^ 23) := by field_simp
      _ ≤ 1 / (16 * (10 ^ 4) ^ 23) := by gcongr
      _ ≤ 0.01 := by norm_num

end Parameters
end OneWayActions
