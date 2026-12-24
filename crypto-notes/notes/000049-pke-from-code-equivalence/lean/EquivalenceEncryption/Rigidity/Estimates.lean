import Shared.LinearAlgebra.Numerical

/-! # The arithmetic of the union bound (Section 10.4)

The entries lie in a set of `s` residues, and `p ≥ (4 s)⁴`. -/

noncomputable section
namespace EquivalenceEncryption.Rigidity
open Finset
variable {p n s r Δ : ℕ}

/-- Each increase of `r` multiplies the contribution to the union bound by at most this factor. -/
def γ (n s : ℕ) : ℝ := 8 * n ^ 3 * s * (4 * s) ^ 10 / 2 ^ n

/-- The two main factors multiply to `(s⁴ / p) ^ (Δ / 8) ≤ 2 ^ (-Δ)`. A further power `p ^ a` does no harm while the whole exponent
of `p` is negative, since then the smallest `p` is the worst. -/
theorem main_factors_le (hs : 0 < s) (large : (4 * s) ^ 4 ≤ p) {a : ℕ} (le : 8 * a ≤ Δ) :
    (p : ℝ) ^ a * (p : ℝ) ^ (-Δ / 8 : ℝ) * (s : ℝ) ^ (Δ / 2 : ℝ) ≤ (4 * s) ^ (4 * a) / 2 ^ Δ := by
  have pos : (0 : ℝ) < s := Nat.cast_pos.2 hs
  have least : (4 * s : ℝ) ^ 4 ≤ p := by exact_mod_cast large
  have negative : (a + -Δ / 8 : ℝ) ≤ 0 := by rify at le; linarith
  have root : (4 : ℝ) ^ (Δ / 2 : ℝ) = 2 ^ Δ := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← Real.rpow_natCast_mul two_pos.le, ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  have value : ((4 * s : ℝ) ^ 4) ^ (a + -Δ / 8 : ℝ) = (4 * s) ^ (4 * a) / (2 ^ Δ * (s : ℝ) ^ (Δ / 2 : ℝ)) := by
    rw [← root, ← Real.mul_rpow (by norm_num) pos.le, ← Real.rpow_natCast_mul (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_sub (by positivity)]
    congr 1
    push_cast
    ring
  have nonzero := Real.rpow_pos_of_pos pos (Δ / 2)
  rw [← Real.rpow_natCast _ a, ← Real.rpow_add (lt_of_lt_of_le (by positivity) least), ← le_div_iff₀ nonzero, div_div, ← value]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) least negative

/-- The product of the number of classes, the number of small matrices in a class, and the probability for each matrix. -/
theorem product_le (long : 24 ≤ n) (hs : 0 < s) (large : (4 * s) ^ 4 ≤ p) (hΔ : max 2 r * (n - 1) ≤ Δ) :
    (2 * p : ℝ) ^ (r + 1) * (n ^ (2 * r) * (s : ℝ) ^ (Δ / 2 + r : ℝ) * (√3 ^ n * (2 * n * p) ^ r * (p : ℝ) ^ (-Δ / 8 : ℝ))) ≤
      2 * √3 ^ n * γ n s ^ max 2 r := by
  have pos : (0 : ℝ) < s := Nat.cast_pos.2 hs
  have hn : 0 < n := by omega
  have main := main_factors_le hs large (a := 2 * r + 1) (Δ := Δ) <| by
    have := Nat.mul_le_mul_left (max 2 r) (show 20 ≤ n - 1 by omega)
    omega
  have polynomial : (4 * n ^ 3 * s : ℝ) ^ r ≤ (4 * n ^ 3 * s) ^ max 2 r := by
    exact_mod_cast Nat.pow_le_pow_right (by positivity) (le_max_right 2 r)
  have powers : (4 * s : ℝ) ^ (4 * (2 * r + 1)) ≤ (4 * s) ^ (10 * max 2 r) := by
    exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega)
  have halves : (2 : ℝ) ^ ((n - 1) * max 2 r) ≤ 2 ^ Δ := pow_le_pow_right₀ one_le_two (by rwa [mul_comm])
  have ratio : γ n s = 4 * n ^ 3 * s * ((4 * s) ^ 10 / 2 ^ (n - 1)) := by
    rw [γ, ← pow_sub_one_mul hn.ne' (2 : ℝ)]
    field_simp
    norm_num
  calc _ = 2 * √3 ^ n * ((4 * n ^ 3 * s) ^ r * (p ^ (2 * r + 1) * (p : ℝ) ^ (-Δ / 8 : ℝ) * (s : ℝ) ^ (Δ / 2 : ℝ))) := by
        rw [Real.rpow_add pos, Real.rpow_natCast, show (4 : ℝ) = 2 * 2 by norm_num]
        simp only [mul_pow]
        ring
    _ ≤ 2 * √3 ^ n * ((4 * n ^ 3 * s) ^ r * ((4 * s) ^ (4 * (2 * r + 1)) / 2 ^ Δ)) := by gcongr _ * (_ * ?_)
    _ ≤ 2 * √3 ^ n * ((4 * n ^ 3 * s) ^ max 2 r * ((4 * s) ^ (10 * max 2 r) / 2 ^ ((n - 1) * max 2 r))) := by
        gcongr _ * (?_ * (?_ / ?_))
    _ = 2 * √3 ^ n * γ n s ^ max 2 r := by rw [pow_mul, pow_mul, ← div_pow, ← mul_pow, ratio]

/-- The sum over `r` is geometric, unless the bound says nothing anyway. -/
theorem sum_over_minRank_le (long : 24 ≤ n) (nontrivial : n * √3 ^ n * γ n s ^ 2 ≤ 1) :
    ∑ r ∈ range n, 2 * √3 ^ n * γ n s ^ max 2 r ≤ n * √3 ^ n * γ n s ^ 2 := by
  have nonneg : 0 ≤ γ n s := by unfold γ; positivity
  have many : (24 : ℝ) ≤ n := by exact_mod_cast long
  generalize γ n s = x at nonneg nontrivial ⊢
  have half : x ≤ 1 / 2 := by
    have one : 1 ≤ √3 ^ n := one_le_pow₀ (Real.one_le_sqrt.2 (by norm_num))
    have : 24 * 1 * x ^ 2 ≤ n * √3 ^ n * x ^ 2 := by gcongr
    exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) (by linarith)
  have each (r : ℕ) : x ^ max 2 r ≤ x ^ 2 * 4 * (1 / 2) ^ r := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_max_left 2 r)
    calc x ^ max 2 r = x ^ 2 * x ^ d := by rw [hd, pow_add]
      _ ≤ x ^ 2 * (1 / 2) ^ d := by gcongr
      _ = x ^ 2 * 4 * (1 / 2) ^ (2 + d) := by ring
      _ ≤ x ^ 2 * 4 * (1 / 2) ^ r :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by positivity)
  have geometric : ∑ r ∈ range n, (1 / 2 : ℝ) ^ r ≤ n / 8 := (sum_geometric_two_le n).trans (by linarith)
  calc _ ≤ ∑ r ∈ range n, 2 * √3 ^ n * (x ^ 2 * 4 * (1 / 2) ^ r) :=
        sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (each r) (by positivity)
    _ = 2 * √3 ^ n * (x ^ 2 * 4 * ∑ r ∈ range n, (1 / 2) ^ r) := by simp only [mul_sum]
    _ ≤ 2 * √3 ^ n * (x ^ 2 * 4 * (n / 8)) := by gcongr
    _ = n * √3 ^ n * x ^ 2 := by ring

/-- From `n = 2¹¹` on, the exponential beats the polynomial. The fraction `13 / 15` is just above `√3 / 2`. -/
theorem polynomial_mul_exponential_le (long : 2 ^ 11 ≤ n) : 8 * (n : ℝ) ^ 7 * (17 * n) ^ 22 * (13 / 15) ^ n ≤ 1 := by
  induction n, long using Nat.le_induction with
  | base => numerical
  | succ n long ih =>
    have next : ((n + 1 : ℕ) : ℝ) ≤ 1001 / 1000 * n := by
      rify at long ⊢
      linarith
    calc _ ≤ 8 * (1001 / 1000 * n : ℝ) ^ 7 * (17 * (1001 / 1000 * n)) ^ 22 * (13 / 15) ^ (n + 1) := by gcongr
      _ = 8 * (n : ℝ) ^ 7 * (17 * n) ^ 22 * (13 / 15) ^ n * ((1001 / 1000) ^ 29 * (13 / 15)) := by ring
      _ ≤ 1 := mul_le_one₀ ih (by positivity) (by norm_num)

end EquivalenceEncryption.Rigidity
