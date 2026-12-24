import NoAdvice.Method.Budget
import NoAdvice.PublicKeys.Games

/-! # The two time bounds

The theorems speak of polynomial and of subexponential time. In both cases the assumption leaves room for the polynomial
loss of a reduction: in the second because a polynomial in 2^(n^(1/2r)) is eventually below 2^(n^(1/r)). -/

namespace NoAdvice
open Pke Filter

theorem regime_polynomial : Regime fun v => 2 ^ v :=
  ⟨fun _ _ => Nat.pow_le_pow_right two_pos, fun c =>
    (eventually_atTop.1 (show ∀ᶠ v : ℕ in atTop, v * c ≤ 2 ^ v by growth)).imp fun _ h v large =>
      (pow_mul ..).ge.trans (Nat.pow_le_pow_right two_pos (h v large))⟩

theorem hardAgainst_polynomial {Hard} (h : ∀ j, Hard fun u => (2 ^ u) ^ j) : HardAgainst Hard fun v => 2 ^ v :=
  fun c => ⟨_, h (2 * c), 1, fun v large => by
    rw [← two_mul, ← pow_succ', ← pow_mul, ← pow_mul]
    exact Nat.pow_le_pow_right two_pos (by linarith [Nat.mul_le_mul_left c large])⟩

/-- Every polynomial in the key length n and in 2^(n^(1/2r)) is eventually below 2^(n^(1/r)). -/
theorem subexponential_le {r : ℕ} (pos : 0 < r) (c : ℕ) :
    ∃ N, ∀ v ≥ N, (2 ^ 2 ^ (v / (2 * r)) + 2 ^ v) ^ c ≤ 2 ^ 2 ^ (v / r) := by
  obtain ⟨N, grows⟩ := eventually_atTop.1 (show ∀ᶠ y : ℕ in atTop, c * (2 * r * (y + 1) + 2) ≤ 2 ^ y by growth)
  refine ⟨N * (2 * r), fun v large => ?_⟩
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  have room := grows _ ((Nat.le_div_iff_mul_le (by omega)).2 large)
  have short := Nat.lt_mul_div_succ v (show 0 < 2 * r by omega)
  have twice : v / (2 * r) + v / (2 * r) ≤ v / r := by rw [mul_comm, ← Nat.div_div_eq_div_mul]; omega
  generalize v / (2 * r) = y at *
  have := pow (Nat.le_add_right (2 ^ y) v)
  have := pow (Nat.le_add_left v (2 ^ y))
  refine (Nat.pow_le_pow_left (show _ ≤ 2 ^ (2 ^ y + v + 1) by omega) c).trans ((pow_mul ..).ge.trans (pow ?_))
  have := Nat.two_pow_pos y
  calc (2 ^ y + v + 1) * c
    _ ≤ 2 ^ y * (2 * r * (y + 1) + 2) * c :=
      Nat.mul_le_mul_right _ (by linarith [Nat.le_mul_of_pos_left (2 * r * (y + 1)) this])
    _ ≤ 2 ^ y * 2 ^ y := by rw [mul_assoc, mul_comm _ c]; gcongr
    _ ≤ 2 ^ (v / r) := (pow_add ..).ge.trans (pow twice)

theorem regime_subexponential {r : ℕ} (pos : 0 < r) : Regime fun v => 2 ^ 2 ^ (v / (2 * r)) :=
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  ⟨fun _ _ le => pow (pow (Nat.div_le_div_right le)), fun c => (subexponential_le pos c).imp fun _ h v large =>
    (Nat.pow_le_pow_left (Nat.le_add_right ..) c).trans ((h v large).trans (pow (pow (Nat.div_le_self ..))))⟩

/-- Hardness against the time 2^(n^δ) leaves room for every polynomial in 2^(n^(1/2r)), if 1/r ≤ δ. -/
theorem hardAgainst_subexponential {Hard} {δ : ℝ} (pos : 0 < δ) (h : Hard fun u => 2 ^ ⌊((2 ^ u : ℕ) : ℝ) ^ δ⌋₊) :
    ∃ r, 0 < r ∧ HardAgainst Hard fun v => 2 ^ 2 ^ (v / (2 * r)) := by
  obtain ⟨r, small⟩ := exists_nat_one_div_lt pos
  have root (v : ℕ) : 2 ^ (v / (r + 1)) ≤ ⌊((2 ^ v : ℕ) : ℝ) ^ δ⌋₊ := Nat.le_floor <| by
    push_cast
    rw [← Real.rpow_natCast_mul zero_le_two, ← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.cast_div_le.trans ?_)
    rw [Nat.cast_succ, div_eq_mul_one_div]
    gcongr
  exact ⟨r + 1, r.succ_pos, fun c => ⟨_, h, (subexponential_le r.succ_pos c).imp fun _ le v large =>
    (le v large).trans (Nat.pow_le_pow_right two_pos (root v))⟩⟩

/-- The working form of `Paper.GivesPublicKeys`. Here a time bound is a function of u, for keys of 2^u bits. -/
def GivesPublicKeys (Hard : (ℕ → ℕ) → Prop) : Prop :=
  ((HardAgainst Hard fun u => 2 ^ u) →
    EncryptionExists (fun j t => t ^ j) ∧
      ObfuscatorExists (fun _ => Unit) (fun i t => i * Nat.log 2 t) fun j t => t ^ j) ∧
  ∀ r, 0 < r → (HardAgainst Hard fun u => 2 ^ 2 ^ (u / (2 * r))) →
    EncryptionExists (fun j t => 2 ^ (j * t)) ∧
      ObfuscatorExists (fun a => F2 → Wiring a) (fun _ t => t) fun j t => 2 ^ (j * t)

end NoAdvice
