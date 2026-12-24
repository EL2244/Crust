import Mathlib
import Foundations.Math.Roots
import Foundations.Extra

/-! The parameters of the bilinear mask of nearly linear length are chosen in `exists_mask_params`. For every `A`,
all large `τ` and every positive input length `lam ≤ τ ^ A`, the bound on the length of the mask is at most `lam τ`,
and the degree that it requires is at most `τ`. -/

open scoped Classical

noncomputable section

namespace Pke.NormalForm

/-- Take `ν = 2 ^ n`, `n = 2 A + 2`, `o = n (n + 2)`, and let `k` be minimal with `lam ≤ ν ^ k`. Then the
mask serves monomials of degree `τ` and its length is at most `lam τ` bits. -/
theorem exists_mask_params (A : ℕ) : ∃ n o τ₀ : ℕ, 1 ≤ o ∧ ∀ τ ≥ τ₀, ∀ lam, 1 ≤ lam → lam ≤ τ ^ A →
    ∀ k, k = Nat.clog (2 ^ n) lam → lam ≤ (2 ^ n) ^ k ∧
      (k * 2 ^ n + 1) ^ ((2 * 2 ^ n - 2) * o * 2 * o) * (2 * 2 ^ n) ^ k ≤ lam * τ ∧
      (2 * 2 ^ n + 1) ^ (n * k / o + 1) + 1 ≤ τ := by
  obtain ⟨n, hn⟩ : ∃ n, n = 2 * (A + 1) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = (2 * 2 ^ n - 2) * (n * (n + 2)) * 2 * (n * (n + 2)) := ⟨_, rfl⟩
  obtain ⟨τ₀, hτ₀⟩ := Filter.eventually_atTop.1 (eventually_mul_log_pow_le (((2 ^ n) ^ (c + 1)) ^ 2) 2 (c * 2))
  refine ⟨n, n * (n + 2), max τ₀ ((2 ^ (n + 3)) ^ 2), Nat.mul_pos (by omega) (by omega),
    fun τ hτ lam hlam hA k hk => ?_⟩
  obtain ⟨hlog, hconst⟩ := max_le_iff.1 hτ
  have hν : 1 < 2 ^ n := Nat.one_lt_two_pow (by omega)
  have hpad : (2 ^ n) ^ k ≤ 2 ^ n * lam :=
    let ⟨_, le, hpad⟩ := exists_le_pow_le_mul hν hlam
    (Nat.pow_le_pow_right hν.le (hk ▸ Nat.clog_le_of_le_pow le)).trans hpad
  -- `4 ^ k ≤ τ`: raising the left side to the power `A + 1` gives `ν ^ k ≤ ν τ ^ A`
  have hνle : 2 ^ n ≤ τ := by
    refine le_trans ?_ hconst
    rw [← pow_mul]
    exact Nat.pow_le_pow_right two_pos (by omega)
  have hsq : (2 ^ k) ^ 2 ≤ τ := by
    refine (Nat.pow_le_pow_iff_left A.succ_ne_zero).1 ?_
    calc ((2 ^ k) ^ 2) ^ (A + 1) = (2 ^ n) ^ k := by simp only [hn, ← pow_mul, mul_assoc, mul_comm k]
      _ ≤ 2 ^ n * lam := hpad
      _ ≤ τ * τ ^ A := Nat.mul_le_mul hνle hA
      _ = τ ^ (A + 1) := (pow_succ' _ _).symm
  have hklog : k ≤ Nat.log 2 τ :=
    Nat.le_log_of_pow_le one_lt_two ((Nat.le_self_pow two_ne_zero _).trans hsq)
  refine ⟨hk ▸ Nat.le_pow_clog hν lam, ?_, ?_⟩
  · have hbase : k * 2 ^ n + 1 ≤ 2 ^ n * (Nat.log 2 τ + 2) := by
      have := Nat.mul_le_mul_right (2 ^ n) hklog
      rw [mul_add, mul_comm (2 ^ n)]
      omega
    have hpoly : (2 ^ n * (k * 2 ^ n + 1) ^ c) ^ 2 ≤ τ :=
      calc _ ≤ (2 ^ n * (2 ^ n * (Nat.log 2 τ + 2)) ^ c) ^ 2 := by gcongr
        _ = ((2 ^ n) ^ (c + 1)) ^ 2 * (Nat.log 2 τ + 2) ^ (c * 2) := by
          rw [mul_pow (2 ^ n) _ c, ← mul_assoc, ← pow_succ', mul_pow, ← pow_mul _ c]
        _ ≤ τ := hτ₀ τ hlog
    calc _ = (k * 2 ^ n + 1) ^ c * 2 ^ k * (2 ^ n) ^ k := by rw [← hc, mul_pow, mul_assoc]
      _ ≤ (k * 2 ^ n + 1) ^ c * 2 ^ k * (2 ^ n * lam) := Nat.mul_le_mul_left _ hpad
      _ = lam * (2 ^ n * (k * 2 ^ n + 1) ^ c * 2 ^ k) := by ring
      _ ≤ lam * τ := Nat.mul_le_mul_left _ (mul_le_of_sq_le hpoly hsq)
  · rw [Nat.mul_div_mul_left _ _ (by omega)]
    have hpow : (2 * 2 ^ n + 1) ^ (k / (n + 2) + 1) ≤ 2 ^ (n + 2) * 2 ^ k :=
      calc _ ≤ (2 ^ (n + 2)) ^ (k / (n + 2) + 1) := Nat.pow_le_pow_left (by rw [pow_add]; omega) _
        _ = 2 ^ (n + 2) * 2 ^ ((n + 2) * (k / (n + 2))) := by rw [pow_succ', pow_mul]
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (Nat.mul_div_le _ _))
    have hpos : 0 < 2 ^ (n + 2) * 2 ^ k := by positivity
    have hend := mul_le_of_sq_le hconst hsq
    rw [pow_succ 2 (n + 2), mul_right_comm] at hend
    omega

end Pke.NormalForm
