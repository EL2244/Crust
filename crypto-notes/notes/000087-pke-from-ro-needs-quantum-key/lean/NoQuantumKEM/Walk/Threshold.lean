import NoQuantumKEM.Walk.Spectral
import Shared.LinearAlgebra.Numerical
import Shared.Probability.Events

/-!
# A threshold that most working pairs clear comfortably

Lemma 7.2. Let `Z t` be the mean dimension of the working subspace. Just below `v` it lies between `2⁻ᵏ` and `2ᵏ`, so
it cannot fall steeply all the way. We put the threshold in a stretch where `Z` is nearly flat, at the spot where it is
flattest. Unlike the paper, we do not ask that `1 / ε` be an integer.
-/

noncomputable section
namespace NoQuantumKEM
open Finset Shared.Quantum
open Real (exp)

variable {Z : ℝ → ℝ} {ε ξ v : ℝ} {k m : ℕ}

/-- Somewhere in `[v - ε, v]` lies a stretch of length `2 ξ` on which `Z` loses at most a fraction `ε`. -/
theorem exists_flat_stretch (anti : Antitone Z) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (hk : 1 ≤ k) (hξ : ξ = ε ^ 2 / (4 * k))
    (large : 1 / 2 ^ k ≤ Z v) (small : Z (v - ε) ≤ 2 ^ k) :
    ∃ a, v - ε ≤ a ∧ a + 2 * ξ ≤ v ∧ (1 - ε) * Z a ≤ Z (a + 2 * ξ) := by
  by_contra steep
  have one_le_k : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have ξ_pos : 0 < ξ := by rw [hξ]; positivity
  have falls (i : ℕ) (fits : i * (2 * ξ) ≤ ε) : Z (v - ε + i * (2 * ξ)) ≤ exp (-(i * ε)) * 2 ^ k := by
    induction i with
    | zero => simpa using small
    | succ i ih =>
      push_cast at fits ⊢
      have nonneg : 0 ≤ i * (2 * ξ) := by positivity
      calc _ = Z (v - ε + i * (2 * ξ) + 2 * ξ) := congrArg Z (by ring)
        _ ≤ (1 - ε) * Z (v - ε + i * (2 * ξ)) := le_of_not_ge fun flat => steep ⟨_, by linarith, by linarith, flat⟩
        _ ≤ (1 - ε) * (exp (-(i * ε)) * 2 ^ k) := mul_le_mul_of_nonneg_left (ih (by linarith)) (by linarith)
        _ ≤ exp (-ε) * (exp (-(i * ε)) * 2 ^ k) :=
          mul_le_mul_of_nonneg_right (Real.one_sub_le_exp_neg ε) (by positivity)
        _ = _ := by rw [← mul_assoc, ← Real.exp_add, show -ε + -(i * ε) = -((i + 1) * ε) by ring]
  -- So many stretches fit that `Z` would fall by more than a factor `4ᵏ`.
  obtain ⟨N, few, many⟩ : ∃ N : ℕ, N ≤ 2 * k / ε ∧ 2 * k / ε < N + 1 :=
    ⟨_, Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
  have fits : N * (2 * ξ) ≤ ε :=
    (mul_le_mul_of_nonneg_right few (by positivity)).trans_eq (by rw [hξ]; field_simp; ring)
  have four_lt : 4 < exp (3 / 2) := by numerical
  have too_steep : 2 ^ k * 2 ^ k < exp (N * ε) :=
    calc _ = (4 : ℝ) ^ k := by rw [← mul_pow]; norm_num
      _ < exp (3 / 2) ^ k := pow_lt_pow_left₀ four_lt (by norm_num) (by omega)
      _ ≤ _ := by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by linarith [(div_lt_iff₀ hε).1 many])
  have bound := large.trans ((anti (by linarith)).trans (falls N fits))
  rw [Real.exp_neg, inv_mul_eq_div, div_le_div_iff₀ (by positivity) (Real.exp_pos _)] at bound
  linarith

/-- Cut a stretch into `m` pieces. On one of them, with the midpoint `t`, the fall of `Z` is at most the average. -/
theorem exists_flattest_piece (Z : ℝ → ℝ) (a : ℝ) (hξ : 0 < ξ) (hm : 1 ≤ m) :
    ∃ t, a ≤ t ∧ t ≤ a + ξ ∧ Z (t - ξ / (2 * m)) - Z (t + ξ / (2 * m)) ≤ (Z a - Z (a + ξ)) / m := by
  have m_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have whole : m * (2 * (ξ / (2 * m))) = ξ := by field_simp
  have ζ_pos : 0 < ξ / (2 * m) := by positivity
  generalize ξ / (2 * m) = ζ at whole ζ_pos ⊢
  obtain ⟨i, hi, least⟩ : ∃ i ∈ range m,
      Z (a + i * (2 * ζ)) - Z (a + (i + 1 : ℕ) * (2 * ζ)) ≤ (Z a - Z (a + ξ)) / m := by
    refine exists_le_of_sum_le ⟨0, mem_range.2 hm⟩ ?_
    rw [sum_range_sub' fun i : ℕ => Z (a + i * (2 * ζ)), sum_const, card_range, nsmul_eq_mul,
      mul_div_cancel₀ _ m_pos.ne', whole, Nat.cast_zero, zero_mul, add_zero]
  have inside : ((i + 1 : ℕ) : ℝ) * ζ ≤ m * ζ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (mem_range.1 hi)) ζ_pos.le
  have nonneg : 0 ≤ i * ζ := by positivity
  push_cast at inside least
  refine ⟨a + i * (2 * ζ) + ζ, by linarith, by linarith, ?_⟩
  rwa [add_sub_cancel_right, show a + i * (2 * ζ) + ζ + ζ = a + (i + 1) * (2 * ζ) by ring]

variable {Ω W : Type} [Finite Ω] [Nonempty Ω] [Fintype W] [DecidableEq W]

/-- The paper's `Z(t)`: the dimension of the working subspace, on average over the oracles. -/
def meanDim (V : Ω → Op W) (t : ℝ) : ℝ := (unif Ω).ex fun U => workingDim t (V U)

/-- **Lemma 7.2**, with `β = 1 / m`. There is a threshold `t` that all but a fraction `ε` of the working pairs clear by
the margin `ξ`, and that has very few eigenvalues very close to it. -/
theorem exists_threshold {V : Ω → Op W} (hV : ∀ U, (V U).IsHermitian) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (hk : 1 ≤ k)
    (hm : 1 ≤ m) (hξ : ξ = ε ^ 2 / (4 * k)) (short : Fintype.card W ≤ 2 ^ k)
    (good : 1 / 2 ^ k ≤ (unif Ω).pr fun U => ∃ τ, IsDensity τ ∧ v ≤ expectation (V U) τ) :
    ∃ t, v - ε ≤ t ∧ t ≤ v ∧ 0 < meanDim V t ∧ meanDim V t - meanDim V (t + ξ) ≤ ε * meanDim V t ∧
      meanDim V (t - ξ / (2 * m)) - meanDim V (t + ξ / (2 * m)) ≤ meanDim V t / m := by
  have k_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have ξ_pos : 0 < ξ := by rw [hξ]; positivity
  have anti : Antitone (meanDim V) := fun s t le => Law.ex_mono _ fun U => antitone_workingDim (hV U) le
  have large : 1 / 2 ^ k ≤ meanDim V v := good.trans <|
    Law.pr_le_ex _ (fun U => workingDim_nonneg (hV U) v) fun U ⟨_, hτ, passes⟩ => one_le_workingDim (hV U) hτ passes
  have small : meanDim V (v - ε) ≤ 2 ^ k :=
    Law.ex_le_const _ fun U => (workingDim_le_card (hV U) _).trans (by exact_mod_cast short)
  generalize meanDim V = Z at anti large small ⊢
  obtain ⟨a, above, below, flat⟩ := exists_flat_stretch anti hε hε2 hk hξ large small
  obtain ⟨t, left, right, least⟩ := exists_flattest_piece Z a ξ_pos hm
  have pos : 0 < Z a := (large.trans (anti (by linarith))).trans_lt' (by positivity)
  have half := mul_le_mul_of_nonneg_right hε2 pos.le
  have still (s : ℝ) (le : s ≤ a + 2 * ξ) : (1 - ε) * Z a ≤ Z s := flat.trans (anti le)
  refine ⟨t, above.trans left, by linarith, by linarith [still t (by linarith)], ?_, least.trans ?_⟩
  · linarith [still (t + ξ) (by linarith), mul_le_mul_of_nonneg_left (anti left) (by linarith : 0 ≤ 1 - ε)]
  · exact div_le_div_of_nonneg_right (by linarith [still t (by linarith), still (a + ξ) (by linarith)]) m.cast_nonneg

end NoQuantumKEM
