import SecretSBoxes.Exponents

/-!
# The two exponents of Theorem 3.1

Sets of `j` tags contribute at most `b ^ j` to the bound on a test, for the number `b` below. For small `j` it is about
`N ^ (ρ + 1 - r/2)`, and for `j` near `N ^ s` it is about `N ^ (ρ - (1 - s)(r - 1))`. The two hypotheses of the theorem say
exactly that these exponents are negative.
-/

noncomputable section
namespace SecretSBoxes.LowDegree
open Filter Real

/-- The number `b_j` of the paper, where `c` is the constant of Lemma 10.2. -/
def contribution (c : ℝ) (r w M j : ℕ) : ℝ := exp 1 * M / j * (N w * (c * (√(w / N w) + r * j / N w)) ^ r)

/-- A constant and a power of `w = log N` are absorbed by any increase in the exponent of `N`. -/
theorem absorb_logarithms (C : ℝ) (k : ℕ) {a b : ℝ} (lt : a < b) :
    ∀ᶠ w : ℕ in atTop, C * w ^ k * (N w : ℝ) ^ a ≤ (N w : ℝ) ^ b := by
  have small : ∀ᶠ n : ℕ in atTop, C * Nat.log 2 n ^ k * (n : ℝ) ^ a ≤ (n : ℝ) ^ b := by growth
  simpa only [Nat.log_pow one_lt_two] using for_large_N small

/-- The two regimes, for messages of `n + 1` words. -/
theorem contribution_le {c : ℝ} (hc : 0 < c) (n : ℕ) (ρ s : ℝ) : ∃ C₁ C₂ : ℝ, ∀ w M j : ℕ,
    M ≤ (N w : ℝ) ^ ρ → 1 ≤ j → j ≤ (N w : ℝ) ^ s →
      contribution c (n + 1) w M j ≤
        C₁ * w ^ (n + 1) * (N w : ℝ) ^ (ρ + 1 - (n + 1) / 2) + C₂ * (N w : ℝ) ^ (ρ - (1 - s) * n) := by
  obtain ⟨C, nonneg, hC⟩ : ∃ C ≥ (0 : ℝ), C = exp 1 * c ^ (n + 1) * 2 ^ n := ⟨_, by positivity, rfl⟩
  refine ⟨C, C * (n + 1) ^ (n + 1), fun w M j few one small => ?_⟩
  have one : (1 : ℝ) ≤ j := by exact_mod_cast one
  have pos : (0 : ℝ) < N w := by exact_mod_cast N_pos w
  rw [contribution, Nat.cast_succ]
  generalize (N w : ℝ) = x at few small pos
  have root : √(w / x) ≤ w * x ^ (-(1 / 2) : ℝ) := by
    rw [sqrt_div (by positivity), rpow_neg pos.le, ← sqrt_eq_rpow, div_eq_mul_inv]
    gcongr
    exact sqrt_le_iff.2 ⟨by positivity, by exact_mod_cast Nat.le_self_pow two_ne_zero w⟩
  have ratio : j / x ≤ x ^ (s - 1) := by
    rw [rpow_sub_one pos.ne']
    gcongr
  calc exp 1 * M / j * (x * (c * (√(w / x) + (n + 1) * j / x)) ^ (n + 1))
      ≤ exp 1 * M / j * (x * (c ^ (n + 1) * (2 ^ n * (√(w / x) ^ (n + 1) + ((n + 1) * (j / x)) ^ (n + 1))))) := by
        rw [mul_pow c, mul_div_assoc ((n : ℝ) + 1)]
        gcongr _ * (_ * (_ * ?_))
        exact add_pow_le (by positivity) (by positivity) (n + 1)
    _ = C * (M / j * x * √(w / x) ^ (n + 1)) + C * (n + 1) ^ (n + 1) * (M * (j / x) ^ n) := by
        rw [hC, mul_pow, pow_succ (j / x)]
        generalize (j / x) ^ n = t
        field_simp
    _ ≤ C * (x ^ ρ / 1 * x * (w * x ^ (-(1 / 2) : ℝ)) ^ (n + 1)) + C * (n + 1) ^ (n + 1) * (x ^ ρ * (x ^ (s - 1)) ^ n) := by
        gcongr
    _ = _ := by
        rw [show ρ + 1 - (n + 1) / 2 = ρ + 1 + -(1 / 2) * ((n + 1 : ℕ) : ℝ) by push_cast; ring,
          show ρ - (1 - s) * n = ρ + (s - 1) * n by ring]
        simp only [rpow_add pos, rpow_mul pos.le, rpow_natCast, rpow_one, mul_pow]
        ring

/-- In the range of Theorem 3.1, every `b_j` with `j ≤ N ^ s` is polynomially small. -/
theorem contribution_small {c : ℝ} (hc : 0 < c) {r : ℕ} {ρ s : ℝ} (long : 2 ≤ r) (few : ρ < r / 2 - 1)
    (low : s < 1 - ρ / (r - 1)) : ∃ γ > (0 : ℝ), ∀ᶠ w in atTop, ∀ j ∈ Finset.Icc 1 ⌊(N w : ℝ) ^ s⌋₊,
      contribution c r w ⌊(N w : ℝ) ^ ρ⌋₊ j ≤ (N w : ℝ) ^ (-γ) / 2 := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  rw [Nat.cast_succ] at few low
  have first : ρ + 1 - (n + 1) / 2 < 0 := by linarith
  have second : ρ - (1 - s) * n < 0 := by
    rw [add_sub_cancel_right] at low
    exact sub_neg.2 ((div_lt_iff₀ (by exact_mod_cast (by omega : 0 < n))).1 (by linarith))
  obtain ⟨e, above, negative⟩ := exists_between (max_lt first second)
  obtain ⟨C₁, C₂, bound⟩ := contribution_le hc n ρ s
  refine ⟨-e, neg_pos.2 negative, ?_⟩
  filter_upwards [absorb_logarithms (4 * C₁) (n + 1) (max_lt_iff.1 above).1,
    absorb_logarithms (4 * C₂) 0 (max_lt_iff.1 above).2] with w h₁ h₂ j hj
  rw [Finset.mem_Icc, Nat.le_floor_iff (by positivity)] at hj
  have := bound w ⌊(N w : ℝ) ^ ρ⌋₊ j (Nat.floor_le (by positivity)) hj.1 hj.2
  rw [pow_zero] at h₂
  rw [neg_neg]
  linarith

end SecretSBoxes.LowDegree
