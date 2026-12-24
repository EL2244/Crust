import Standards.Fips180.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.NumberTheory.PrimeCounting

/-! The constants of FIPS 180-4 from roots of primes (`Nat.nth Nat.Prime 0 = 2`), and the padding as a least solution. -/
namespace Standards.Fips180

/-- `y` is the first `w` bits of the fractional part of the `n`-th root of prime number `t`, if it is so for an
integer part `i`. -/
theorem root_prime (n w t y : ℕ) [NeZero n] (hy : y < 2 ^ w)
    (h : ∃ i < 8, let Y := i * 2 ^ w + y; let p := Y ^ n / (2 ^ w) ^ n + 1
      (2 ^ w) ^ n * p < (Y + 1) ^ n ∧ p.Prime ∧ Nat.count Nat.Prime p = t) :
    ⌊2 ^ w * Int.fract ((Nat.nth Nat.Prime t : ℝ) ^ (1 / n : ℝ))⌋₊ = y := by
  obtain ⟨i, -, h2, hp, rfl⟩ := h
  rw [Nat.nth_count hp]
  have h1 := (Nat.lt_mul_div_succ ((i * 2 ^ w + y) ^ n) (show 0 < (2 ^ w) ^ n by positivity)).le
  generalize (i * 2 ^ w + y) ^ n / (2 ^ w) ^ n + 1 = p at *
  have hr : ((p : ℝ) ^ (1 / n : ℝ)) ^ n = p := by
    rw [one_div, Real.rpow_inv_natCast_pow (by positivity) (NeZero.ne n)]
  have h0 : 0 ≤ (p : ℝ) ^ (1 / n : ℝ) := by positivity
  generalize (p : ℝ) ^ (1 / n : ℝ) = r at *
  have lo : (i : ℝ) * 2 ^ w + y ≤ 2 ^ w * r :=
    le_of_pow_le_pow_left₀ (NeZero.ne n) (by positivity) (by rw [mul_pow, hr]; exact_mod_cast h1)
  have hi : 2 ^ w * r < (i : ℝ) * 2 ^ w + y + 1 :=
    lt_of_pow_lt_pow_left₀ n (by positivity) (by rw [mul_pow, hr]; exact_mod_cast h2)
  have hy' : (y : ℝ) + 1 ≤ 2 ^ w := by exact_mod_cast hy
  have hw : (0 : ℝ) < 2 ^ w := by positivity
  have hy0 : (0 : ℝ) ≤ y := by positivity
  have : ⌊r⌋ = i := Int.floor_eq_iff.2 ⟨by push_cast; nlinarith, by push_cast; nlinarith⟩
  rw [Int.fract, this, Nat.floor_eq_iff (by push_cast; nlinarith)]
  push_cast
  constructor <;> nlinarith

theorem SHA256.K_eq (t : Fin 64) : K[t].toNat =
    ⌊2 ^ 32 * Int.fract ((Nat.nth Nat.Prime t : ℝ) ^ (1 / 3 : ℝ))⌋₊ := by
  exact_mod_cast (root_prime 3 32 _ _ (BitVec.isLt _) (by revert t; decide +kernel)).symm

theorem SHA512.K_eq (t : Fin 80) : K[t].toNat =
    ⌊2 ^ 64 * Int.fract ((Nat.nth Nat.Prime t : ℝ) ^ (1 / 3 : ℝ))⌋₊ := by
  exact_mod_cast (root_prime 3 64 _ _ (BitVec.isLt _) (by revert t; decide +kernel)).symm

theorem SHA256.H0_eq (j : Fin 8) : H0[j].toNat =
    ⌊2 ^ 32 * Int.fract √(Nat.nth Nat.Prime j)⌋₊ := by
  rw [Real.sqrt_eq_rpow]
  exact_mod_cast (root_prime 2 32 _ _ (BitVec.isLt _) (by revert j; decide +kernel)).symm

theorem SHA384.H0_eq (j : Fin 8) : H0[j].toNat =
    ⌊2 ^ 64 * Int.fract √(Nat.nth Nat.Prime (8 + j))⌋₊ := by
  rw [Real.sqrt_eq_rpow]
  exact_mod_cast (root_prime 2 64 _ _ (BitVec.isLt _) (by revert j; decide +kernel)).symm

theorem SHA512.H0_eq (j : Fin 8) : H0[j].toNat =
    ⌊2 ^ 64 * Int.fract √(Nat.nth Nat.Prime j)⌋₊ := by
  rw [Real.sqrt_eq_rpow]
  exact_mod_cast (root_prime 2 64 _ _ (BitVec.isLt _) (by revert j; decide +kernel)).symm

/-- The text gives no origin for these words. They are the low halves of those of SHA-384. -/
theorem SHA224.H0_eq : H0 = SHA384.H0.map (·.setWidth 32) := by decide +kernel

/-- The text gives no origin for these words. They are `⌊2^30 √c⌋` for `c` = 2, 3, 5 and 10. -/
theorem SHA1.K_eq (t : Fin 80) : (K t).toNat = Nat.sqrt (4 ^ 30 * #v[2, 3, 5, 10][t.val / 20]) := by
  rw [Nat.eq_sqrt']; revert t; decide +kernel

theorem pad512_least (M : Bits) (h) : ∃ k, IsLeast {k | M.length + 1 + k ≡ 448 [MOD 512]} k ∧
    pad512 M h = M ++ [1] ++ .replicate k 0 ++ (bitsMsb (n := 64) (.ofNat _ M.length)).toList := by
  obtain ⟨k, hk, hk', e⟩ := pad512_eq M h
  exact ⟨k, ⟨hk, fun j (hj : _ % 512 = 448) => by omega⟩, e⟩

theorem pad1024_least (M : Bits) (h) : ∃ k, IsLeast {k | M.length + 1 + k ≡ 896 [MOD 1024]} k ∧
    pad1024 M h = M ++ [1] ++ .replicate k 0 ++ (bitsMsb (n := 128) (.ofNat _ M.length)).toList := by
  obtain ⟨k, hk, hk', e⟩ := pad1024_eq M h
  exact ⟨k, ⟨hk, fun j (hj : _ % 1024 = 896) => by omega⟩, e⟩

/-- The string has the decimal digits of `t`, with no leading zero. -/
theorem SHA512_t.name_eq : ∀ t < 512, 0 < t → name t = [0x53, 0x48, 0x41, 0x2D, 0x35, 0x31, 0x32, 0x2F] ++
    (Nat.digits 10 t).reverse.map fun d => BitVec.ofNat 8 (0x30 + d) := by
  decide +kernel

end Standards.Fips180
