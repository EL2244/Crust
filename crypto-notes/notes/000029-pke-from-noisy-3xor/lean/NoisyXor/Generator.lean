import NoisyXor.Generator.Matrix

/-! # A generator with rare errors (Section 6)

* `Generator/Tilting`: dice that are tilted by fair bets on noisy values give tosses that look uniform.
* `Generator/Die`: if the bets are double or nothing, the dice settle on one face.
* `Generator/OneStep`: so a noisy local generator turns words into somewhat shorter words, with rare errors.
* `Generator/Feedback`: repeating this gives any polynomial stretch.
* `Generator/Matrix`: sums of copies are the rows of a noisy lookup matrix.

This file chooses the constants. The noisy local generator itself comes from `Generator/FromParities` or, in Theorem 5.7, from
`Generator/TwoCopies`. -/

noncomputable section
namespace NoisyXor
open Complexity Cryptography Filter

namespace WordGenerator
variable {d l : ℕ}

theorem addressLength_le (t : ℕ) : addressLength d l t ≤ 2 ^ t * l := by
  induction t with
  | zero => simp [addressLength]
  | succ t ih =>
    have := (addressLength d l t).div_le_self d
    rw [addressLength, pow_succ', mul_assoc]
    omega

/-- It takes `2 d` applications to double the length of an address. -/
theorem two_pow_le_addressLength (hd : 0 < d) (long : d ≤ l) (e : ℕ) : 2 ^ e * l ≤ addressLength d l (2 * d * e) := by
  have steady (t i : ℕ) : addressLength d l t + i * (addressLength d l t / d) ≤ addressLength d l (t + i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have := Nat.div_le_div_right (c := d) ((Nat.le_add_right _ _).trans ih)
      rw [← add_assoc, addressLength, add_one_mul]
      omega
  induction e with
  | zero => simp [addressLength]
  | succ e ih =>
    refine le_trans ?_ (steady (2 * d * e) (2 * d))
    have pos := Nat.div_pos (long.trans (le_addressLength d l (2 * d * e))) hd
    have := Nat.lt_mul_div_succ (addressLength d l (2 * d * e)) hd
    rw [pow_succ', mul_assoc]
    nlinarith

end WordGenerator

open WordGenerator in
/-- **Lemma 6.4.** A noisy local generator gives noisy lookup matrices. Its advantage has to be below `1 / z`, because a word
collects `O(z)` secrets. -/
theorem matrices_of_generator (k : ℕ) {d : ℕ} {μ : ℝ} (hd : 0 < d) (nonneg : 0 ≤ μ) (rate : μ < 1 / 2) :
    ∃ x, ∀ U, ∃ e > 0, ∀ G, Gives (NoisyGenerator G k μ d e) (NoisyMatrices G x U) := by
  have bias : 0 < (1 - 2 * μ) ^ 2 := pow_pos (by linarith) 2
  obtain ⟨C, hC⟩ := exists_nat_ge (12 / (1 - 2 * μ) ^ 2)
  rw [div_le_iff₀' bias] at hC
  have two_le : 2 ≤ C := by
    have : (1 - 2 * μ) ^ 2 ≤ 1 := by nlinarith
    exact_mod_cast show (2 : ℝ) ≤ C by nlinarith [Nat.cast_nonneg (α := ℝ) C]
  obtain ⟨x, hx⟩ : ∃ x, ((k + 2 ^ k) * C) ^ (2 * d) ≤ 2 ^ x := ⟨_, Nat.lt_two_pow_self.le⟩
  refine ⟨x, fun U => ?_⟩
  -- There are at most `T` applications, and all lengths are at most `A z`.
  obtain ⟨T, hT⟩ : ∃ T, T = 2 * d * U := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = 2 ^ (x * (U + 1)) * U := ⟨_, rfl⟩
  refine ⟨4 * T * A + 1, by omega, fun G => ⟨T + stepCost k A + 30 * U + 91, by omega, ?_⟩⟩
  filter_upwards [eventually_ge_atTop d] with z large L _ generators e l N q he hl _ stretched hN hq short K ν
  have hz : 0 < z := by omega
  have he' : e ≤ U := Nat.lt_two_pow_self.le.trans he
  have reaches := stretched.trans (two_pow_le_addressLength hd (large.trans hl) e)
  have steps : 2 * d * e ≤ T := hT ▸ Nat.mul_le_mul_left _ he'
  have both : (k + 2 ^ k) ^ (2 * d * e) * C ^ (2 * d * e) ≤ K := by
    rw [← mul_pow, pow_mul]
    exact (Nat.pow_le_pow_left hx e).trans ((pow_mul ..).ge.trans (two_pow_le (Nat.mul_le_mul_left x e.le_succ)))
  generalize 2 * d * e = t at reaches steps both
  have lookups : (k + 2 ^ k) ^ t ≤ K := (Nat.le_mul_of_pos_right _ (by positivity)).trans both
  have words : C ^ t ≤ K := (Nat.le_mul_of_pos_left _ (by positivity)).trans both
  have fits {a b : ℕ} (ha : a ≤ K) (hb : b ≤ U * z) : a * b ≤ A * z := by
    rw [hA, mul_assoc]
    exact Nat.mul_le_mul (ha.trans (two_pow_le (by gcongr))) hb
  let γ := T + stepCost k (A * z)
  have cost : t * 2 ^ stepCost k (A * z) ≤ 2 ^ γ := mul_le_two_pow (steps.trans Nat.lt_two_pow_self.le) le_rfl
  have level : γ + 30 * ν + 1 ≤ (T + stepCost k A + 30 * U + 91) * (L + z) := by
    have : stepCost k (A * z) ≤ stepCost k A * z := by
      simp only [stepCost]
      linarith only [hz, Nat.le_mul_of_pos_right (2 ^ k) hz]
    simp only [γ, ν]
    linarith only [this, hN, hz, Nat.zero_le ((T + stepCost k A + 30 * U) * L), Nat.le_mul_of_pos_right T hz]
  have : NeZero l := ⟨by omega⟩
  have : NeZero q := ⟨by omega⟩
  have : NeZero (C ^ t * q) := ⟨by positivity⟩
  obtain ⟨g⟩ := iterate (G := G) (k := k) (d := d) (l := l) (ε := 1 / ((4 * T * A + 1 : ℕ) * z)) nonneg (by linarith) hC
    (fits words short) (S := 2 ^ (γ + 30 * ν + 1))
    (fun v hv => (generators v ((z.div_le_self _).trans (hl.trans hv)) _ level).imp fun F hard =>
      hard.mono le_rfl (by have := hl.trans hv; gcongr))
    t q (2 ^ (γ + 30 * ν)) le_rfl rfl (by have := two_pow_le (γ.le_add_right (30 * ν)); omega)
    ((addressLength_le t).trans (fits ((Nat.pow_le_pow_left two_le t).trans words) (by omega))) (fits lookups (by omega))
  obtain ⟨address⟩ : Nonempty (Str N ↪ Fin (2 ^ addressLength d l t)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using two_pow_le reaches)
  refine (g.mono le_rfl le_rfl cost ?_).exists_matrix address rfl lookups ((mul_assoc ..).ge.trans (Nat.mul_le_mul_right q both))
  rw [← mul_assoc, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast show t * (C ^ t * q) * 4 ≤ 1 * ((4 * T * A + 1) * z) by
    linarith only [hz, Nat.mul_le_mul steps (fits words short)]

end NoisyXor
