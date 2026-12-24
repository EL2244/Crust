import DepthThree.Decomposition
import Shared.LinearAlgebra.GrowthTactic

/-!
# The union bound over closures

There are too many narrow CNFs for a union bound, but there are few closures of small samples. So a random function
that is very unlikely to be correlated with any one set is likely to be uncorrelated with all CNFs of logarithmic width.
The paper makes this argument twice, in Step 1 of Proposition 10.2 and in Step 2 of Theorem 12.3.
-/

noncomputable section

namespace DepthThree

open Filter Finset Real

/-- A function that is nearly balanced on every closure is nearly uncorrelated with every narrow CNF. -/
theorem cnfCorrelation_le_of_closures {ι : Type} [Fintype ι] [DecidableEq ι] {d j u N : ℕ} (hd : Fintype.card ι = d)
    (hj : 0 < j) (hjd : j ≤ d) (hu : 0 < u) (hud : u ≤ d)
    (hN : (4 * exp 1 * d / u) ^ j * (j * log (2 * exp 1 * d / j)) < N) {g : (ι → Bool) → ℝ} (hg : ∀ x, |g x| ≤ 1)
    {τ : ℝ} (balanced : ∀ Y : Fin N → ι → Bool, correlation g (· ∈ closure j Y) ≤ τ) :
    cnfCorrelation j g ≤ (1 / 2) ^ u + (2 * exp 1 * d / u) ^ u * τ := by
  classical
  have pos : (0 : ℝ) < Fintype.card (ι → Bool) := Nat.cast_pos.2 Fintype.card_pos
  have eq (Z : Finset (ι → Bool)) : correlation g (· ∈ Z) = |(∑ x ∈ Z, g x) / Fintype.card (ι → Bool)| := by
    rw [correlation_eq, ex_unif, sum_ite_mem, univ_inter]
  refine cnfCorrelation_le fun S narrow => ?_
  obtain ⟨S, rfl⟩ : ∃ Z : Finset (ι → Bool), S = (· ∈ Z) := ⟨univ.filter S, by simp⟩
  obtain ⟨pieces, closures, disjoint, few, remainder⟩ := decomposition hd hj hjd hu hud hN narrow
  rw [eq, ← sum_sdiff (biUnion_subset.2 fun Z hZ => (closures Z hZ).1 : pieces.biUnion id ⊆ S), add_div]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [← eq]
    exact (correlation_le_pr hg _).trans (by rwa [pr_unif_mem, div_le_iff₀ pos])
  · rw [sum_biUnion disjoint, sum_div]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => τ) fun Z hZ => ?_).trans ?_)
    · obtain ⟨Y, rfl⟩ := (closures Z hZ).2
      exact (eq _).ge.trans (balanced Y)
    · rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right few ((abs_nonneg _).trans (balanced fun _ _ => false))

variable {η κ γ θ : ℝ}

/-- At width `j = κ log d`, with `u = η d`, samples of `d^γ` points are enough. -/
private theorem eventually_sample_small (hη : 0 < η) (hκ : 0 < κ) (hL : 0 < logb 2 (4 * exp 1 / η))
    (hγ : κ * logb 2 (4 * exp 1 / η) < γ) : ∀ᶠ d : ℕ in atTop, ∀ j u : ℕ, 0 < j → j ≤ κ * logb 2 d → η * d ≤ u →
      (4 * exp 1 * d / u) ^ j * (j * log (2 * exp 1 * d / j)) < ⌊(d : ℝ) ^ γ⌋₊ := by
  have two := two_rpow_logb (by positivity : 0 < 4 * exp 1 / η)
  generalize logb 2 (4 * exp 1 / η) = L at hL hγ two
  obtain ⟨a, ha, a0, aγ⟩ : ∃ a, a = κ * L ∧ 0 < a ∧ a < γ := ⟨_, rfl, by positivity, hγ⟩
  have large : ∀ᶠ d : ℕ in atTop, (1 : ℝ) ≤ d ∧ (d : ℝ) ^ a * (κ * logb 2 d * (2 + log d)) < ⌊(d : ℝ) ^ γ⌋₊ := by
    clear ha hγ two
    growth
  filter_upwards [large] with d ⟨one, lt⟩ j u j0 hj hu
  have d0 : (0 : ℝ) < d := by linarith
  have j1 : (1 : ℝ) ≤ j := Nat.one_le_cast.2 j0
  have u0 : (0 : ℝ) < u := lt_of_lt_of_le (by positivity) hu
  have log0 := log_nonneg one
  have power : (4 * exp 1 * d / u) ^ j ≤ (d : ℝ) ^ a := by
    calc _ ≤ ((2 : ℝ) ^ L) ^ j := pow_le_pow_left₀ (by positivity) (by
          rw [two, div_le_div_iff₀ u0 hη]
          linarith [mul_le_mul_of_nonneg_left hu (exp_pos 1).le]) j
      _ ≤ _ := by
          rw [← rpow_natCast, ← rpow_mul zero_le_two, ← two_rpow_mul_logb d0, ha]
          exact rpow_le_rpow_of_exponent_le one_le_two (by linarith [mul_le_mul_of_nonneg_left hj hL.le])
  have logarithm : log (2 * exp 1 * d / j) ≤ 2 + log d := by
    rw [log_div (by positivity) (by linarith), log_mul (by positivity) d0.ne', log_mul two_ne_zero (exp_pos 1).ne',
      log_exp]
    linarith [log_nonneg j1, log_two_lt_one]
  grw [logarithm, power, hj]
  exact lt

/-- With `u = η d`, the remainder and the pieces each contribute at most `2^(-ηd)`. -/
private theorem pieces_small (hη : 0 < η) {d u : ℕ} (d0 : (0 : ℝ) < d) (hu : η * d ≤ u)
    (hθ : logb 2 (4 * exp 1 / η) * u ≤ θ * d) :
    (1 / 2) ^ u + (2 * exp 1 * d / u) ^ u * (2 : ℝ) ^ (-θ * d) ≤ 2 * (2 : ℝ) ^ (-η * d) := by
  have u0 : (0 : ℝ) < u := lt_of_lt_of_le (by positivity) hu
  have remainder : (1 / 2) ^ u ≤ (2 : ℝ) ^ (-η * d) := by
    rw [one_div, inv_pow, ← rpow_natCast, ← rpow_neg zero_le_two]
    exact rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have base : 2 * exp 1 * d / u ≤ (2 : ℝ) ^ (logb 2 (4 * exp 1 / η) - 1) := by
    rw [rpow_sub_one two_ne_zero, two_rpow_logb (by positivity), div_div, div_le_div_iff₀ u0 (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hu (exp_pos 1).le]
  have pieces : (2 * exp 1 * d / u) ^ u * (2 : ℝ) ^ (-θ * d) ≤ (2 : ℝ) ^ (-η * d) := by
    grw [base]
    rw [← rpow_natCast, ← rpow_mul zero_le_two, ← rpow_add two_pos]
    exact rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  linarith

/-- **From one set to all narrow CNFs.** Let `g` be a random function of `d` variables whose correlation with any one
set exceeds `2^(-θd)` with probability at most `δ`. Then its correlation with the CNFs of width `κ log d` exceeds
`2 · 2^(-ηd)` with probability at most `2^(d^(1+γ)) · δ`. -/
theorem union_bound (hη : 0 < η) (hη1 : η < 1) (hκ : 0 < κ) (hγ : κ * logb 2 (4 * exp 1 / η) < γ)
    (hθ : η * logb 2 (4 * exp 1 / η) < θ) :
    ∀ᶠ d : ℕ in atTop, ∀ (ι Ω : Type) [Fintype ι] (μ : Law Ω) (g : Ω → (ι → Bool) → ℝ) (δ : ℝ),
      Fintype.card ι = d → (∀ a x, |g a x| ≤ 1) → (∀ W, (μ.pr fun a => (2 : ℝ) ^ (-θ * d) < correlation (g a) W) ≤ δ) →
      (μ.pr fun a => 2 * (2 : ℝ) ^ (-η * d) < cnfCorrelation ⌊κ * logb 2 d⌋₊ (g a)) ≤
        (2 : ℝ) ^ (d : ℝ) ^ (1 + γ) * δ := by
  have hL : 0 < logb 2 (4 * exp 1 / η) := logb_pos one_lt_two ((one_lt_div hη).2 (by linarith [add_one_le_exp 1]))
  have large : ∀ᶠ d : ℕ in atTop, (0 : ℝ) < d ∧ 0 < ⌊κ * logb 2 d⌋₊ ∧ ⌊κ * logb 2 d⌋₊ ≤ d := by growth
  have slack : ∀ᶠ d : ℕ in atTop, logb 2 (4 * exp 1 / η) ≤ (θ - η * logb 2 (4 * exp 1 / η)) * d :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.2 hθ)).eventually_ge_atTop _
  filter_upwards [large, slack, eventually_sample_small hη hκ hL hγ]
    with d ⟨d0, hj, hjd⟩ slack sample ι Ω _ μ g δ hd hg one
  classical
  have ηd : 0 < η * d := by positivity
  have hN := sample _ ⌈η * d⌉₊ hj (Nat.floor_le (by positivity)) (Nat.le_ceil _)
  have small := pieces_small (θ := θ) hη d0 (Nat.le_ceil _)
    (by linarith [mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one ηd.le).le hL.le])
  calc _ ≤ μ.pr fun a => ∃ Y : Fin ⌊(d : ℝ) ^ γ⌋₊ → ι → Bool,
          (2 : ℝ) ^ (-θ * d) < correlation (g a) (· ∈ closure ⌊κ * logb 2 d⌋₊ Y) :=
        μ.pr_mono fun a high => by_contra fun no => high.not_ge <| le_trans (cnfCorrelation_le_of_closures hd hj hjd
          (Nat.ceil_pos.2 ηd) (Nat.ceil_le.2 (mul_le_of_le_one_left d0.le hη1.le)) hN (hg a)
          fun Y => not_lt.1 fun h => no ⟨Y, h⟩) small
    _ ≤ Fintype.card (Fin ⌊(d : ℝ) ^ γ⌋₊ → ι → Bool) * δ := μ.pr_exists_le_card_mul_const fun Y => one _
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ ((μ.pr_nonneg _).trans (one fun _ => True))
        simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, hd, ← pow_mul, Nat.cast_pow, Nat.cast_ofNat]
        rw [← rpow_natCast, rpow_add d0, rpow_one, Nat.cast_mul]
        exact rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) d0.le)

end DepthThree
