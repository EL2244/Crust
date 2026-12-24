import SearchToDecision.Analysis.Noise
import SearchToDecision.Analysis.Fourier
import Shared.Probability.RandomLinear

/-!
# How the variance decays under `T`

A step divides the variance by at least `q²`, and the rate of decay can only slow down.
-/

noncomputable section
namespace SearchToDecision
open Matrix
open Fintype (card)

/-- A log-convex sequence that has risen above its first term never falls again. -/
theorem le_of_logConvex {W : ℕ → ℝ} (nonneg : ∀ i, 0 ≤ W i) (convex : ∀ i, W (i + 1) ^ 2 ≤ W i * W (i + 1 + 1)) {D : ℕ}
    (risen : W 0 < W D) (L : ℕ) : W D ≤ W (L + D) := by
  have falling (i : ℕ) : W (i + 1) < W i → W i ≤ W 0 := by
    induction i with
    | zero => exact fun _ => le_rfl
    | succ i ih =>
      intro falls
      have fell : W (i + 1) < W i := by nlinarith [convex i, nonneg i, nonneg (i + 1 + 1)]
      exact fell.le.trans (ih fell)
  induction L with
  | zero => rw [zero_add]
  | succ L ih =>
    rw [add_right_comm]
    exact ih.trans (not_lt.1 fun falls => (ih.trans (falling _ falls)).not_gt risen)

variable {F ρ ι : Type} [Field F] [Fintype F] [Fintype ρ] [Fintype ι] (m : ℕ) (f : Matrix ρ ι F → ℝ)

omit [Fintype ι] in
theorem pr_orthogonal_le {Ξ : Matrix ρ ι F} (ne : Ξ ≠ 0) : ℙ[D : Matrix ρ (Fin m) F, Dᵀ * Ξ = 0] ≤ 1 / (card F : ℝ) ^ m := by
  obtain ⟨j, column⟩ : ∃ j, Ξᵀ j ≠ 0 := not_forall.1 fun zero => ne (Matrix.ext fun r j => congrFun (zero j) r)
  calc ℙ[D : Matrix ρ (Fin m) F, Dᵀ * Ξ = 0] ≤ (law fun D : Matrix ρ (Fin m) F => Ξᵀ j ᵥ* D).pr (· = 0) := by
        rw [pr_law]
        exact Law.pr_mono _ fun D zero => funext fun i => (dotProduct_comm (Ξᵀ j) (Dᵀ i)).trans (congrFun₂ zero i j)
    _ = 1 / (card F : ℝ) ^ m := by rw [law_vecMul column, pr_unif_eq]; simp

/-- A step keeps a nonzero frequency with probability at most `1/q`. -/
theorem mean_mul_T_le : 𝔼 Y, f Y * T m f Y ≤ (𝔼 Y, f Y) ^ 2 + Var f / (card F : ℝ) ^ m := by
  classical
  calc 𝔼 Y, f Y * T m f Y = 𝔼 D : Matrix ρ (Fin m) F, 𝔼 B : Matrix (Fin m) ι F, 𝔼 Y, f Y * f (Y + D * B) := by
        simp only [Law.ex_comm _ (unif (Matrix ρ ι F)), Law.ex_const_mul, T]
    _ = 𝔼 D : Matrix ρ (Fin m) F, ∑ Ξ : Matrix ρ ι F, if Dᵀ * Ξ = 0 then fourierWeight f Ξ else 0 :=
        Law.ex_congr _ fun D => mean_autocorrelation f (fun B : Matrix (Fin m) ι F => D * B) (fun Ξ : Matrix ρ ι F => Dᵀ * Ξ)
          fun Ξ B => pair_mul_left Ξ D B
    _ = ∑ Ξ : Matrix ρ ι F, ℙ[D : Matrix ρ (Fin m) F, Dᵀ * Ξ = 0] * fourierWeight f Ξ := by
        simp only [Law.ex_sum, Law.ex_ite, mul_zero, add_zero]
    _ ≤ (𝔼 Y, f Y) ^ 2 + Var f / (card F : ℝ) ^ m := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0), variance_eq_sum_fourierWeight, Finset.sum_div, fourierWeight_zero]
        refine add_le_add (mul_le_of_le_one_left (sq_nonneg _) (Law.pr_le_one _ _)) (Finset.sum_le_sum fun Ξ mem => ?_)
        have := fourierWeight_nonneg f Ξ
        grw [pr_orthogonal_le m (Finset.ne_of_mem_erase mem), one_div_mul_eq_div]

variable {m} in
theorem half_variance_le (pos : 0 < m) : Var f / 2 ≤ 𝔼 Y, f Y ^ 2 - 𝔼 Y, f Y * T m f Y := by
  have two_le : (2 : ℝ) ≤ (card F : ℝ) ^ m := by exact_mod_cast Nat.one_lt_pow pos.ne' Fintype.one_lt_card
  grw [mean_mul_T_le m f, ← two_le]
  linarith [(unif _).variance_eq f]

theorem variance_T : Var (T m f) = 𝔼 Y, T m (fun Z => f Z - 𝔼 Z, f Z) Y ^ 2 := by
  rw [Law.variance, show (unif _).ex (T m f) = _ from mean_T m f]
  exact Law.ex_congr _ fun Y => by rw [T_sub_fun, T_const]

theorem variance_T_le_div : Var (T m f) ≤ Var f / (card F : ℝ) ^ (2 * m) := by
  have gap := mean_mul_T_le (2 * m) fun Z => f Z - 𝔼 Z, f Z
  have same : Var (fun Z => f Z - 𝔼 Z, f Z) = Var f := by simpa only [sub_eq_add_neg] using Law.variance_add_const _ f _
  rw [same, Law.ex_sub, Law.ex_const, sub_self, zero_pow two_ne_zero, zero_add] at gap
  refine le_trans (le_of_eq ?_) gap
  rw [variance_T, two_mul, T_add, mean_mul_T m fun Z => f Z - 𝔼 Z, f Z]
  simp only [sq]

theorem variance_T_le : Var (T m f) ≤ Var f :=
  (variance_T_le_div m f).trans (div_le_self (Law.variance_nonneg _ _) (one_le_pow₀ (Nat.one_le_cast.2 Fintype.card_pos)))

theorem variance_T_logConvex : Var (T (m + 1) f) ^ 2 ≤ Var (T m f) * Var (T (m + 1 + 1) f) := by
  simp only [variance_T]
  generalize (fun Z => f Z - 𝔼 Z, f Z) = g
  refine le_trans (le_of_eq ?_) (Law.ex_mul_sq_le _ (T m g) (T (m + 1 + 1) g))
  rw [add_comm (m + 1) 1, T_add 1, mean_mul_T, ← T_add, add_comm 1 m]
  simp only [sq]

/-- The variance is log-convex in the number of steps. So if the first `D` steps lose less than a factor `r` each on average,
then no later step loses more. -/
theorem variance_T_le_mul {D : ℕ} {r : ℝ} (hr : 0 < r) (bounded : Var f ≤ 1) (slow : 1 / r ^ D < Var (T D f)) (L : ℕ) :
    Var (T D f) ≤ r ^ L * Var (T (L + D) f) := by
  rw [div_lt_iff₀' (by positivity)] at slow
  have rises := le_of_logConvex (W := fun i => r ^ i * Var (T i f)) (fun i => by positivity)
    (fun i => by linear_combination (r ^ (i + 1)) ^ 2 * variance_T_logConvex i f) (slow.trans_le' (by simpa using bounded)) L
  refine le_of_mul_le_mul_left (rises.trans_eq ?_) (pow_pos hr D)
  rw [pow_add, mul_left_comm, mul_assoc]

end SearchToDecision
