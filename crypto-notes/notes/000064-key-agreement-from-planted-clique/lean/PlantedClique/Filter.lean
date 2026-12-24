import CliqueToHypergraph.Signs.Basic

/-!
# The filter (Section 9.1)

Bob sends his signal at a random strength `r`, and multiplies his bit by a random sign `τ`. In a power series in `r`,
multiplying by `τ` and averaging keeps the term of degree `k` and removes the next `D` terms. This is Lemma 9.2(a).
Part (b), which applies it to a Fourier expansion, is in `Contiguity/Filtering.lean`.
-/

noncomputable section

namespace PlantedClique

open CliqueToHypergraph Finset

variable {k D d : ℕ} {r₀ : ℝ}

/-- **Definition 9.1.** The pair `(r, τ)` starts at `(r₀, 1)`. In step `j = 1, …, D`, a fair coin either halves `r` or
multiplies `τ` by a fresh sign of mean `-2^(-k-j)`. Here the steps are counted from 0, and the product of these signs
is drawn all at once. -/
def filterLaw (k D : ℕ) (r₀ : ℝ) : Law (ℝ × Bool) :=
  (unif (Fin D → Bool)).bind fun halve =>
    (randomSign (∏ j, if halve j then 1 else -(1 / 2) ^ (k + j + 1))).map fun τ =>
      (r₀ * ∏ j, if halve j then 1 / 2 else 1, τ)

/-- The factor `E[τ r^k]` with which the term of degree `k` passes the filter. -/
def filterGain (k D : ℕ) (r₀ : ℝ) : ℝ := (filterLaw k D r₀).ex fun p => sgn p.2 * p.1 ^ k

/-- The strength lies between 0 and `r₀`. -/
theorem filter_strength (nonneg : 0 ≤ r₀) {p : ℝ × Bool} (mem : p ∈ (filterLaw k D r₀).support) :
    0 ≤ p.1 ∧ p.1 ≤ r₀ := by
  simp only [filterLaw, Law.mem_support_bind, Law.mem_support_map] at mem
  obtain ⟨halve, -, τ, -, rfl⟩ := mem
  have factor (j) (_ : j ∈ univ) : (0 : ℝ) ≤ if halve j then 1 / 2 else 1 := by split_ifs <;> norm_num
  exact ⟨mul_nonneg nonneg (prod_nonneg factor),
    mul_le_of_le_one_right nonneg (prod_le_one₀ factor fun j _ => by split_ifs <;> norm_num)⟩

/-- The paper's step `j` multiplies `E[τ r^d]` by `(2^(-d) - 2^(-k-j)) / 2`. -/
theorem filter_moment (k D d : ℕ) (r₀ : ℝ) : ((filterLaw k D r₀).ex fun p => sgn p.2 * p.1 ^ d)
    = r₀ ^ d * ∏ j : Fin D, ((1 / 2) ^ d - (1 / 2) ^ (k + j + 1)) / 2 := by
  have unclipped (halve : Fin D → Bool) : |∏ j, if halve j then 1 else -(1 / 2 : ℝ) ^ (k + j + 1)| ≤ 1 := by
    rw [abs_prod]
    refine prod_le_one₀ (fun _ _ => abs_nonneg _) fun j _ => ?_
    split_ifs
    · simp
    · rw [abs_neg, abs_pow]; exact pow_le_one₀ (abs_nonneg _) (by norm_num [abs_of_pos])
  -- Given the fair coins, the mean of τ r^d is a product with one factor for each of them.
  have steps := ex_unif_prod fun (j : Fin D) (halve : Bool) =>
    (if halve then 1 else -(1 / 2 : ℝ) ^ (k + j + 1)) * (if halve then 1 / 2 else 1) ^ d
  simp only [filterLaw, Law.ex_bind, Law.ex_map, Law.ex_mul_const, ex_randomSign_sgn, clip_of_abs_le (unclipped _)]
  simp only [mul_pow, mul_left_comm _ (r₀ ^ d), Law.ex_const_mul, ← prod_pow, ← prod_mul_distrib, steps]
  exact congrArg _ (prod_congr rfl fun j _ => by simp [ex_unif_bool, neg_add_eq_sub])

/-- **Lemma 9.2(a).** The filter removes the degrees `k + 1, …, k + D`. -/
theorem filter_removes (low : k < d) (high : d ≤ k + D) (r₀ : ℝ) :
    ((filterLaw k D r₀).ex fun p => sgn p.2 * p.1 ^ d) = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt low
  rw [filter_moment, prod_eq_zero (mem_univ ⟨j, by omega⟩) (by simp), mul_zero]

/-- **Lemma 9.2(a).** It keeps the degree `k`, at a loss of at most a factor `2^(k+2)` in each step. -/
theorem le_filterGain (k D : ℕ) (nonneg : 0 ≤ r₀) : r₀ ^ k / 2 ^ ((k + 2) * D) ≤ filterGain k D r₀ := by
  have step (j : ℕ) : 1 / 2 ^ (k + 2) ≤ ((1 / 2 : ℝ) ^ k - (1 / 2) ^ (k + j + 1)) / 2 := by
    have later : (1 / 2 : ℝ) ^ (k + j + 1) ≤ (1 / 2) ^ (k + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    rw [← one_div_pow, pow_add _ k 2]
    rw [pow_succ _ k] at later
    linarith
  rw [filterGain, filter_moment, div_eq_mul_one_div, pow_mul, ← one_div_pow, ← Fin.prod_const D]
  gcongr _ * ∏ j, ?_ with j
  exact step j

theorem filterGain_le (k D : ℕ) (nonneg : 0 ≤ r₀) : filterGain k D r₀ ≤ r₀ ^ k :=
  Law.ex_le_const_support _ fun p mem => by
    obtain ⟨low, high⟩ := filter_strength nonneg mem
    grw [le_abs_self (sgn p.2), abs_sgn, one_mul, high]

theorem abs_filterGain_le_one (k D : ℕ) (nonneg : 0 ≤ r₀) (weak : r₀ ≤ 1) : |filterGain k D r₀| ≤ 1 := by
  rw [abs_of_nonneg (le_trans (by positivity) (le_filterGain k D nonneg))]
  exact (filterGain_le k D nonneg).trans (pow_le_one₀ nonneg weak)

end PlantedClique
