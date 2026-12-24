import SparseSearchToDecision.Parameters.Hardness

/-!
# Subexponential hardness (Theorem 3.4)

Take `b = 2` and `L = 4 r`, where `r = ⌈n ^ δ⌉`. If `δ` is small, then these parameters are affordable, and the
reduction turns a distinguisher of size `2 ^ r` into a circuit of size `2 ^ O(r log n)`, which is below `2 ^ n ^ α`.
-/

noncomputable section
namespace SparseSearchToDecision
open Complexity Cryptography Filter

variable {t : ℕ} {σ γ α δ : ℝ}

theorem monotone_subexponential (nonneg : 0 ≤ α) : Monotone (subexponential α) := fun n _ le =>
  Nat.floor_mono
    (Real.rpow_le_rpow_of_exponent_le one_le_two (Real.rpow_le_rpow n.cast_nonneg (Nat.cast_le.2 le) nonneg))

theorem eventually_size_le_subexponential (C : ℕ) (δ_pos : 0 < δ) (lt : δ < α) :
    ∀ᶠ n : ℕ in atTop, (2 ^ ⌈(n : ℝ) ^ δ⌉₊ + 1) * n ^ (C * (4 * ⌈(n : ℝ) ^ δ⌉₊)) ≤ subexponential α n := by
  growth

/-- If `δ` is small, then a loss of `n ^ γ` pays for `b = 2` and `L = 4 r`. -/
theorem eventually_affordable (C : ℕ) (one_le : 1 ≤ σ) (δ_pos : 0 < δ) (for_samples : δ < γ / 9)
    (for_range : (t + 2) * δ < t - 2 * σ) : ∀ᶠ n : ℕ in atTop,
      Affordable C t n (power n σ) 2 (4 * ⌈(n : ℝ) ^ δ⌉₊) ((n : ℝ) ^ (2 * γ / 3)) (power n γ) := by
  have range : ∀ᶠ n : ℕ in atTop, C ≤ n ∧ 0 < power n σ ∧ 0 < 4 * ⌈(n : ℝ) ^ δ⌉₊ ∧ 2 ≤ n ∧
      C * (4 * ⌈(n : ℝ) ^ δ⌉₊) ^ (t + 2) * power n σ ^ 2 ≤ n ^ t := by growth
  have samples : ∀ᶠ n : ℕ in atTop,
      C * ((2 + (n : ℝ) ^ (2 * γ / 3)) * (4 * ⌈(n : ℝ) ^ δ⌉₊) ^ 3 * Nat.log 2 n) ≤ power n γ := by growth
  filter_upwards [range, samples] with n ⟨large, m_pos, L_pos, two, sparse⟩ samples
  exact ⟨⟨large, m_pos, L_pos, le_rfl, two, sparse⟩, by simpa using samples⟩

/-- **Theorem 3.4**, for both problems and in either model. -/
theorem looksRandomSubexponentially_of_hard (model : Positions) (k : ℕ) (one_le : 1 ≤ σ) (below : σ < t / 2)
    (γ_pos : 0 < γ) (α_pos : 0 < α) : ∃ δ₀ > 0,
    ∀ {P : ℕ → Predicate k} {Hard : (ℕ → ℕ) → Prop}, Reduces model P t σ γ Hard → Hard (subexponential α) →
      ∀ δ, 0 < δ → δ < δ₀ → LooksRandomSubexponentially (hypergraphs k σ model) P t δ := by
  refine ⟨min α (min (γ / 9) ((t - 2 * σ) / (t + 2))),
    lt_min α_pos (lt_min (by linarith) (div_pos (by linarith) (by positivity))), ?_⟩
  rintro P Hard ⟨C, reduces⟩ hard δ δ_pos small
  rw [lt_min_iff, lt_min_iff, lt_div_iff₀' (c := (t : ℝ) + 2) (by positivity)] at small
  obtain ⟨for_size, for_samples, for_range⟩ := small
  have bound := subexponential_advantage_le_of_weak (σ := σ) model k (three_le_of_exponent one_le below) δ_pos
    (by linarith)
  filter_upwards [reduces _ (monotone_subexponential α_pos.le) hard,
    eventually_affordable C one_le δ_pos for_samples for_range, eventually_size_le_subexponential C δ_pos for_size,
    bound] with n rulesOut affordable size bound _
  rw [Nat.cast_pow, Nat.cast_ofNat]
  exact pseudorandomGiven_planted_iff.2 fun D circuit => bound _ _ (rulesOut _ _ _ D affordable size circuit)

end SparseSearchToDecision
