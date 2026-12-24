import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecificLimits.Normed

/-!
The first 8062 bits of π and of e after the point. Partial sums of series, with each term scaled by `2 ^ 8100` and rounded
down, come within `2 ^ 16` of the scaled numbers.
-/
namespace Standards.Constants
open Finset Real

/-- Rounding each of `n` terms changes a sum by at most `n`. -/
theorem abs_sum_sub_le (n S : ℕ) (s : ℕ → ℤ) (d : ℕ → ℕ) (hs : ∀ i, |s i| = 1) :
    |∑ i ∈ range n, s i * (S / d i : ℝ) - (∑ i ∈ range n, s i * (S / d i : ℕ) : ℤ)| ≤ n := by
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp))
  rw [← mul_sub, abs_mul, ← Int.cast_abs, hs, ← Nat.floor_div_eq_div (K := ℝ)]
  simpa using Nat.abs_sub_floor_le (a := (S / d i : ℝ)) (by positivity)

/-- `S arctan (1 / m)`, from `n` terms. -/
def arccot (S m n : ℕ) : ℤ := ∑ i ∈ range n, (-1) ^ i * (S / (m ^ (2 * i + 1) * (2 * i + 1)) : ℕ)

theorem arccot_bound {S m n : ℕ} (hm : 1 < m) (h : S ≤ m ^ (2 * n + 1)) :
    |S * arctan (m : ℝ)⁻¹ - arccot S m n| ≤ n + 1 := by
  have hm' : (1 : ℝ) < m := by exact_mod_cast hm
  let f (i : ℕ) : ℝ := S / (m ^ (2 * i + 1) * (2 * i + 1) : ℕ)
  have hs : HasSum (fun i => (-1) ^ i * f i) (S * arctan (m : ℝ)⁻¹) := by
    convert (hasSum_arctan (x := (m : ℝ)⁻¹) (by simpa using inv_lt_one_of_one_lt₀ hm')).mul_left (S : ℝ) using 2
    simp only [f, inv_pow]; push_cast; field_simp
  have ha : Antitone f := fun i j hij => by simp only [f]; gcongr
  have h1 := alternating_series_error_bound f ha (hs.summable.abs.congr fun i => by
    rw [abs_mul, abs_neg_one_pow, one_mul, abs_of_nonneg (by positivity)]) n
  have h2 := abs_sum_sub_le n S (fun i => (-1) ^ i) (fun i => m ^ (2 * i + 1) * (2 * i + 1)) (by simp)
  have h3 : f n ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast h.trans (Nat.le_mul_of_pos_right _ (by omega))) (by positivity)
  rw [hs.tsum_eq] at h1
  simp only [Int.cast_pow, Int.cast_neg, Int.cast_one] at h2
  exact (abs_sub_le ..).trans ((add_le_add (h1.trans h3) h2).trans_eq (add_comm ..))

/-- Machin's formula. -/
def pi (S : ℕ) : ℤ := 16 * arccot S 5 1750 - 4 * arccot S 239 520

def e (S : ℕ) : ℤ := ∑ i ∈ range 1000, 1 * (S / i.factorial : ℕ)

theorem pi_bound {S : ℕ} (h : S ≤ 5 ^ (2 * 1750 + 1) ∧ S ≤ 239 ^ (2 * 520 + 1)) : |S * π - pi S| ≤ 2 ^ 16 := by
  have h1 := arccot_bound (by decide) h.1
  have h2 := arccot_bound (by decide) h.2
  rw [pi, show π = 16 * arctan 5⁻¹ - 4 * arctan 239⁻¹ by linarith [four_mul_arctan_inv_5_sub_arctan_inv_239]]
  push_cast at h1 h2 ⊢
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

theorem e_bound {S : ℕ} (h : S ≤ Nat.factorial 1000) : |S * exp 1 - e S| ≤ 2 ^ 16 := by
  have h1 := exp_bound (x := 1) (n := 1000) (by simp) (by decide)
  have h2 := abs_sum_sub_le 1000 S (fun _ => 1) Nat.factorial (by simp)
  have h4 : (0 : ℝ) < Nat.factorial 1000 := by positivity
  have h5 : |S * exp 1 - ∑ i ∈ range 1000, (1 : ℤ) * (S / i.factorial : ℝ)| ≤ 2 := by
    have : ∑ i ∈ range 1000, (1 : ℤ) * (S / i.factorial : ℝ) = S * ∑ i ∈ range 1000, 1 ^ i / (i.factorial : ℝ) := by
      simp [mul_sum, div_eq_mul_inv]
    rw [this, ← mul_sub, abs_mul, Nat.abs_cast]
    refine (mul_le_mul (Nat.cast_le.2 h) h1 (abs_nonneg _) h4.le).trans ?_
    generalize (Nat.factorial 1000 : ℝ) = F at h4
    norm_num; field_simp; norm_num
  exact (abs_sub_le ..).trans ((add_le_add h5 h2).trans (by norm_num))

/-- If the ends of the interval agree on all but the last 38 bits, they give the floors. -/
theorem floor_eq {c : ℝ} {A : ℤ} {K : ℕ} (h : |(2 ^ (K + 38) : ℕ) * c - A| ≤ 2 ^ 16)
    (hA : (A - 2 ^ 16) / 2 ^ 38 = (A + 2 ^ 16) / 2 ^ 38) (k : ℕ) (hk : k ≤ K) :
    ⌊2 ^ k * c⌋ = (A + 2 ^ 16) / 2 ^ 38 / 2 ^ (K - k) := by
  have shift (i j : ℕ) : ⌊2 ^ i * c⌋ = ⌊2 ^ (i + j) * c⌋ / 2 ^ j := by
    have := Int.floor_div_natCast (2 ^ (i + j) * c) (2 ^ j)
    push_cast at this
    rw [← this]; congr 1; field_simp; ring
  rw [shift k (K - k), Nat.add_sub_cancel' hk, shift K 38]
  rw [abs_le, Nat.cast_pow, Nat.cast_ofNat] at h
  have h1 : A - 2 ^ 16 ≤ ⌊2 ^ (K + 38) * c⌋ := Int.le_floor.2 (by push_cast; linarith)
  have h2 : ⌊2 ^ (K + 38) * c⌋ ≤ A + 2 ^ 16 := Int.floor_le_iff.2 (by push_cast; linarith)
  congr 1
  omega

theorem floor_pi (k : ℕ) (hk : k ≤ 8062 := by decide) :
    ⌊2 ^ k * π⌋ = (pi (2 ^ (8062 + 38)) + 2 ^ 16) / 2 ^ 38 / 2 ^ (8062 - k) :=
  floor_eq (pi_bound (by decide +kernel)) (by decide +kernel) k hk

theorem floor_e (k : ℕ) (hk : k ≤ 8062 := by decide) :
    ⌊2 ^ k * exp 1⌋ = (e (2 ^ (8062 + 38)) + 2 ^ 16) / 2 ^ 38 / 2 ^ (8062 - k) :=
  floor_eq (e_bound (by decide +kernel)) (by decide +kernel) k hk

end Standards.Constants
