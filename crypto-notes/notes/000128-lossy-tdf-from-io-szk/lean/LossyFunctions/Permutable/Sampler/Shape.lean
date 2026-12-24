import LossyFunctions.Permutable.Midpoint
import LossyFunctions.Permutable.Sampler.Missing

/-!
# The shape of the hypergeometric law

Divided by its largest value, its mass is a product of two chances of missing a set. So it is bell shaped, and it can be
approximated throughout any multiple of the width of the bell.
-/

noncomputable section
namespace LossyFunctions.Permutable
open Finset

/-- The distance from `j` to the nearer of the two roundings of `t / 2`. -/
def offset (t j : ℕ) : ℕ := (j - (t + 1) / 2) + (t / 2 - j)

/-- The mass at `j` divided by that at the center, given a way to compute the chance of a miss. -/
def bell (miss : ℕ → ℕ → ℕ → ℚ) (n t j : ℕ) : ℚ :=
  miss (t / 2) (t % 2 + offset t j) (offset t j) * miss (n - (t + 1) / 2) (t % 2 + offset t j) (offset t j)

/-- The width of the bell, up to a constant factor. -/
def width (n t : ℕ) : ℕ := (min (t / 2) (n - (t + 1) / 2)).sqrt + 1

theorem choose_mul_choose {n l l' e d : ℕ} (total : n = l + e + l') (h : d ≤ l) :
    n.choose (l + e) * n.choose l * (miss l (e + d) d * miss l' (e + d) d) =
      n.choose (l + (e + d)) * n.choose (l - d) := by
  rcases lt_or_ge l' d with full | h'
  · simp [miss_eq_zero full, Nat.choose_eq_zero_of_lt (show n < l + (e + d) by omega)]
  have choose (c a b : ℕ) (h : c = a + b) : (c.choose a : ℚ) = c.factorial / (a.factorial * b.factorial) :=
    h ▸ Nat.cast_add_choose ..
  rw [miss, miss, choose n (l + e) l', choose n l (l' + e), choose n (l + (e + d)) (l' - d),
    choose n (l - d) (l' + (e + d)), choose l d (l - d), choose l' d (l' - d),
    choose (l + (e + d)) d (l + e), choose (l' + (e + d)) d (l' + e)]
  · field_simp
  all_goals omega

variable {n t j p : ℕ}

theorem mass_hypergeometric (h : t ≤ 2 * n) (j : ℕ) : (hypergeometric n t h).mass j =
    if j ≤ t then (n.choose j * n.choose (t - j) / (2 * n).choose t : ℝ) else 0 := by
  simp only [hypergeometric, Law.mass_ofFinset, mem_range_succ_iff, Nat.cast_mul]

theorem bell_proportional (h : t ≤ 2 * n) : ∃ Z : ℝ, ∀ j, bell miss n t j = Z * (hypergeometric n t h).mass j := by
  refine ⟨(2 * n).choose t / (n.choose (t / 2 + t % 2) * n.choose (t / 2)), fun j => ?_⟩
  rw [mass_hypergeometric]
  split_ifs with inside
  · have product : n.choose (t / 2 + t % 2) * n.choose (t / 2) * bell miss n t j = n.choose j * n.choose (t - j) := by
      rw [bell, choose_mul_choose (by omega) (by unfold offset; omega), offset]
      rcases le_or_gt j (t / 2) with left | right
      · rw [mul_comm]
        congr 3 <;> omega
      · congr 3 <;> omega
    have product : (n.choose (t / 2 + t % 2) * n.choose (t / 2) * bell miss n t j : ℝ) =
        n.choose j * n.choose (t - j) := by
      exact_mod_cast product
    have ne {a b : ℕ} (h : a ≤ b) : (b.choose a : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos h).ne'
    rw [← product, div_mul_div_cancel₀' (ne h), mul_div_cancel_left₀ _ (mul_ne_zero (ne (by omega)) (ne (by omega)))]
  · simp [bell, miss_eq_zero (show t / 2 < offset t j by unfold offset; omega)]

theorem bell_center : bell miss n t (t / 2) = 1 := by
  simp [bell, miss, show offset t (t / 2) = 0 by unfold offset; omega]

theorem le_bell (near : 2 * offset t j < width n t) : 1 / 4 ≤ bell miss n t j := by
  have half (l : ℕ) (le : min (t / 2) (n - (t + 1) / 2) ≤ l) : 1 / 2 ≤ miss l (t % 2 + offset t j) (offset t j) := by
    have square := (Nat.le_sqrt.1 (Nat.le_of_lt_succ near)).trans le
    generalize offset t j = d at *
    have few : (d * (t % 2 + d : ℕ) * 2 : ℚ) ≤ 1 * (l + 1) := by
      exact_mod_cast (by linarith [Nat.le_mul_self d, Nat.mul_le_mul_left d (show t % 2 ≤ 1 by omega)] :
        d * (t % 2 + d) * 2 ≤ 1 * (l + 1))
    rw [← div_le_div_iff₀ (by positivity) two_pos, mul_div_assoc] at few
    linarith [le_miss (l := l) (Nat.le_add_left d (t % 2))]
  exact le_trans (by norm_num)
    (mul_le_mul (half _ (min_le_left _ _)) (half _ (min_le_right _ _)) (by norm_num) miss_nonneg)

theorem bell_le (far : width n t * p ≤ offset t j) : bell miss n t j ≤ 1 / 2 ^ p := by
  rcases min_lt_iff.1 (Nat.lt_succ_sqrt (min (t / 2) (n - (t + 1) / 2))) with root | root
  · exact (mul_le_of_le_one_right miss_nonneg miss_le_one).trans (miss_le root far (Nat.le_add_left _ _))
  · exact (mul_le_of_le_one_left miss_nonneg miss_le_one).trans (miss_le root far (Nat.le_add_left _ _))

/-- Within `m` widths of the center, polynomially many terms give `p` binary digits. -/
theorem approx_bell {m : ℕ} (near : offset t j < m * width n t) (p : ℕ) :
    let x := bell (approxMiss (4 * (2 * m * m) + p + 1)) n t j
    0 ≤ x ∧ x ≤ 1 ∧ |x - bell miss n t j| ≤ 2 / 2 ^ p := by
  have square (l : ℕ) (le : min (t / 2) (n - (t + 1) / 2) ≤ l) :
      (offset t j + 1) * (offset t j + 1) ≤ 2 * m * m * (l + 1) := by
    have : width n t * width n t ≤ 2 * (l + 1) := by
      have root := (Nat.sqrt_le _).trans le
      unfold width
      generalize Nat.sqrt _ = r at *
      zify at root ⊢
      linarith [mul_self_nonneg (r - 1 : ℤ)]
    linarith [Nat.mul_self_le_mul_self (Nat.add_one_le_iff.2 near), Nat.mul_le_mul_left (m * m) this]
  have factor (l : ℕ) (le) := approxMiss_spec (g := t % 2 + offset t j) (by omega) (square l le) p
  obtain ⟨above, one, error⟩ := factor _ (min_le_left _ _)
  obtain ⟨above', one', error'⟩ := factor _ (min_le_right _ _)
  refine ⟨mul_nonneg (miss_nonneg.trans above) (miss_nonneg.trans above'),
    mul_le_one₀ one (miss_nonneg.trans above') one', ?_⟩
  rw [bell, bell, abs_of_nonneg (sub_nonneg.2 (mul_le_mul above above' miss_nonneg (miss_nonneg.trans above))),
    div_eq_mul_one_div]
  linarith [mul_le_of_le_one_left (sub_nonneg.2 above') one,
    mul_le_of_le_one_left (sub_nonneg.2 above) (above'.trans one')]

end LossyFunctions.Permutable
