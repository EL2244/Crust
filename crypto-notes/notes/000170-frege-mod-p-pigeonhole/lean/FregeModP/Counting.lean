import FregeModP.Statements
import FregeModP.Matchings
import FregeModP.Functionals
import FregeModP.Counting.RobinsonSchensted
import FregeModP.Counting.Overlap
/-!
# The pigeons have many survivors (Section 10.3)

The dimension is at most the number of good matchings (`Matchings.lean`), and the rank is at least the number of those
of one size with a large gap (`Functionals.lean`). So it remains to show that many good matchings have a large gap.

By the Robinson–Schensted correspondence, the good matchings are counted by the inner product of two unit vectors w_m
and w_n, and those with gap at least `g` by its part on the support of w_(n-g). That is most of it, because the three
vectors are close to each other.
-/
noncomputable section
namespace FregeModP
open Finset Real
open scoped Nat
variable {m n g r : ℕ}

/-- Lemma 10.1, in terms of the unit vectors. -/
theorem card_goodMatchings_eq_inner (hg : g ≤ n) :
    #(goodMatchings m n g) = √(m ! * n !) * ∑ η ∈ tails (n - g), tailVector m η * tailVector n η := by
  rw [card_goodMatchings hg, Nat.cast_sum, mul_sum, sqrt_mul (Nat.cast_nonneg _)]
  refine sum_congr rfl fun η _ => ?_
  have ne (k : ℕ) : √(k !) ≠ 0 := (sqrt_pos.2 (mod_cast k.factorial_pos)).ne'
  rw [mul_mul_mul_comm, tailVector, tailVector, mul_div_cancel₀ _ (ne m), mul_div_cancel₀ _ (ne n), Nat.cast_mul]

/-- **There are at most √(m! n!) good matchings.** -/
theorem card_goodMatchings_le : #(goodMatchings m n 0) ≤ √(m ! * n !) := by
  rw [card_goodMatchings_eq_inner n.zero_le, Nat.sub_zero]
  refine mul_le_of_le_one_right (sqrt_nonneg _) ?_
  have means := sum_le_sum fun η (_ : η ∈ tails n) => two_mul_le_add_sq (tailVector m η) (tailVector n η)
  simp only [mul_assoc, ← mul_sum, sum_add_distrib] at means
  linarith [sum_tailVector_sq_le m (tails n), sum_tailVector_sq_le n (tails n)]

/-- The case of Lemma 10.2 that is used. -/
theorem seven_eighths_le_overlap {b : ℕ} (hb : 2 ≤ b) (hr : 16 ^ 4 * b ^ 6 ≤ r) : 7 / 8 ≤ overlap r (r + b) := by
  have one_le : 1 ≤ r := le_trans (Nat.mul_pos (by norm_num) (Nat.pow_pos (by omega))) hr
  have r_pos : (0 : ℝ) < r := mod_cast one_le
  have fourth : ((b : ℝ) ^ (3 / 2 : ℝ) * (r : ℝ) ^ (-1 / 4 : ℝ)) ^ 4 = b ^ 6 / r := by
    rw [mul_pow, div_eq_mul_inv _ (r : ℝ), ← rpow_neg_one]
    simp only [← rpow_natCast, ← rpow_mul b.cast_nonneg, ← rpow_mul r_pos.le]
    norm_num
  have small : (b : ℝ) ^ (3 / 2 : ℝ) * (r : ℝ) ^ (-1 / 4 : ℝ) ≤ 1 / 16 := by
    refine le_of_pow_le_pow_left₀ four_ne_zero (by norm_num) ?_
    have : (16 : ℝ) ^ 4 * b ^ 6 ≤ r := mod_cast hr
    rw [fourth, div_le_iff₀ r_pos]
    linarith
  linarith [overlap_ge one_le hb]

/-- If w_m and w_n are both close to w_r, then their projections onto its support are close to each other. -/
theorem half_le_projections (hm : 7 / 8 ≤ overlap r m) (hn : 7 / 8 ≤ overlap r n) :
    1 / 2 ≤ ∑ η ∈ tails r, tailVector m η * tailVector n η := by
  have square (x y z : ℝ) : 7 / 2 * (z * x + z * y) ≤ 2 * (x * y) + x ^ 2 + y ^ 2 + 49 / 16 * z ^ 2 := by
    linarith [sq_nonneg (x + y - 7 / 4 * z)]
  have total := sum_le_sum fun η (_ : η ∈ tails r) => square (tailVector m η) (tailVector n η) (tailVector r η)
  simp only [sum_add_distrib, ← mul_sum, sum_tailVector_sq] at total
  unfold overlap at hm hn
  linarith [sum_tailVector_sq_le m (tails r), sum_tailVector_sq_le n (tails r)]

/-- **At least √(m! n!)/2 good matchings have gap at least `g`**, if `g` and the surplus are small compared with
n^(1/6). -/
theorem many_with_large_gap {b : ℕ} (hm : m = r + b) (hn : n = r + g) (hg : 2 ≤ g) (hb : g ≤ b)
    (hr : 16 ^ 4 * b ^ 6 ≤ r) : √(m ! * n !) / 2 ≤ #(goodMatchings m n g) := by
  have pigeons : 7 / 8 ≤ overlap r m := hm ▸ seven_eighths_le_overlap (hg.trans hb) hr
  have holes : 7 / 8 ≤ overlap r n := hn ▸ seven_eighths_le_overlap hg (le_trans (by gcongr) hr)
  rw [card_goodMatchings_eq_inner (by omega), show n - g = r by omega, ← mul_one_div]
  exact mul_le_mul_of_nonneg_left (half_le_projections pigeons holes) (sqrt_nonneg _)

/-- A matching with a positive gap has one of `n` sizes, so a share 1/n of them have the same size. -/
theorem exists_common_size (m : ℕ) (hn : 0 < n) (hg : 0 < g) :
    ∃ k ∈ range n, (#(goodMatchings m n g) / n : ℝ) ≤ #{μ ∈ goodMatchings m n g | #μ = k} := by
  have sizes (μ) (h : μ ∈ goodMatchings m n g) : #μ ∈ range n := by
    have := (mem_goodMatchings.1 h).2
    rw [gap] at this
    exact mem_range.2 (by omega)
  refine exists_le_card_fiber_of_nsmul_le_card_of_maps_to sizes ⟨0, mem_range.2 hn⟩ ?_
  rw [card_range, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)]

/-- **Theorem 8.1.** -/
theorem large_rank : LargeRank := by
  intro p prime a ha s hs n hn m hm
  have : Fact p.Prime := ⟨prime⟩
  -- The good matchings span every Q_k.
  refine ⟨fun k => (Nat.cast_le.2 (dim_le_card_good p m n k)).trans card_goodMatchings_le, ?_⟩
  -- A gap of g = b - a p^s, where b = a (p+2)^s, has room for a design.
  obtain ⟨b, hb⟩ : ∃ b, b = a * (p + 2) ^ s := ⟨_, rfl⟩
  obtain ⟨g, two_le, hg⟩ : ∃ g, 2 ≤ g ∧ b = g + a * p ^ s := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hs
    have le : a * p ^ s * p ≤ a * (p + 2) ^ s * p := by gcongr; omega
    have pos : 0 < a * (p + 2) ^ s := Nat.mul_pos ha (Nat.pow_pos (by omega))
    have : a * p ^ (s + 1) + 2 ≤ b := by rw [hb, pow_succ, pow_succ]; linarith
    exact ⟨b - a * p ^ (s + 1), by omega, by omega⟩
  have large : 16 ^ 4 * b ^ 6 + g ≤ n := by
    have := Nat.le_self_pow (n := 6) (by omega) b
    rw [mul_assoc, ← hb, mul_pow] at hn
    omega
  -- Many good matchings have such a gap, and those of one size are independent.
  have many := many_with_large_gap (m := m) (n := n) (r := n - g) (b := b) (by omega) (by omega) two_le (by omega)
    (by omega)
  obtain ⟨k, -, common⟩ := exists_common_size (n := n) (g := g) m (by omega) (by omega)
  use k
  calc √(m ! * n !) / (2 * n)
      ≤ #(goodMatchings m n g) / n := by grw [← div_div, many]
    _ ≤ #{μ ∈ goodMatchings m n g | #μ = k} := common
    _ ≤ (board p m n).rank k (k + (2 ^ s - 1)) := Nat.cast_le.2 (card_good_le_rank p hm (by omega) k)

end FregeModP
