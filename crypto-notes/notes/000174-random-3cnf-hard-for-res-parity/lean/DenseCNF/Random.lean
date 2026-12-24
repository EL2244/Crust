import DenseCNF.Expansion
import DenseCNF.Sparsity
import Shared.ProofSystems.RandomCNF.Expansion
import Shared.ProofSystems.RandomCNF.Unsatisfiable
import Shared.LinearAlgebra.GrowthTactic
/-!
# Random formulas (Section 9.2)

In a random formula, any `j ≤ θ` clauses contain at least `(1 + γ) j` variables, where `γ = 1 / log n` and `θ` is a
constant fraction of `t`. Theorem 1.1 is Theorem 9.1 for these values.
-/
noncomputable section
namespace DenseCNF
open ProofSystems Filter Asymptotics

namespace Random
variable {k : ℕ}

/-- The ratio of `t` to `θ`. -/
def margin (k : ℕ) : ℝ := 2 ^ (k + 1) * Real.exp 3

theorem two_le_margin (k : ℕ) : 2 ≤ margin k :=
  (le_self_pow₀ one_le_two k.succ_ne_zero).trans <|
    le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by norm_num))

theorem margin_pos : 0 < margin k := two_pos.trans_le (two_le_margin k)

/-- The union bound over the sets of `j ≤ θ` clauses with few variables is at most the `j`-th power of this number. -/
theorem union_bound_le_half (hk : 3 ≤ k) {n m : ℕ} {θ γ : ℝ} (hn : 0 < n) (hm : 0 < m) (hθ : 1 ≤ θ)
    (hθt : margin k * θ = sparsity k n m) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hnγ : (n : ℝ) ^ γ = 2) :
    Real.exp (1 + (1 + γ)) * (m / θ) * ((1 + γ) * θ / n) ^ (k - (1 + γ)) ≤ 1 / 2 := by
  have inside := calc
    ((1 + γ) * θ / n) ^ (k - (1 + γ)) = ((1 + γ) * θ / n) ^ (k - 1) * (n / ((1 + γ) * θ)) ^ γ := by
        rw [← sub_sub, Real.rpow_sub (by positivity), ← Nat.cast_pred (by omega), Real.rpow_natCast, div_eq_mul_inv,
          ← Real.inv_rpow (by positivity), inv_div]
    _ ≤ (2 * θ / n) ^ (k - 1) * (n : ℝ) ^ γ := by
        gcongr
        · linarith
        · exact div_le_self n.cast_nonneg (one_le_mul_of_one_le_of_one_le (by linarith) hθ)
  have sparse : margin k * θ ^ (k - 2) * m ≤ n ^ (k - 1) := by
    rw [← le_div_iff₀ (by positivity), ← sparsity_pow hk, ← hθt, mul_pow]
    gcongr
    exact le_self_pow₀ (one_le_two.trans (two_le_margin k)) (by omega)
  calc _ ≤ Real.exp 3 * (m / θ) * ((2 * θ / n) ^ (k - 1) * (n : ℝ) ^ γ) := by gcongr; linarith
    _ = margin k * θ ^ (k - 2) * m / n ^ (k - 1) / 2 := by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
        simp only [hnγ, margin, div_pow, Nat.reduceSubDiff]; field_simp; ring
    _ ≤ 1 / 2 := by gcongr; exact div_le_one_of_le₀ sparse (by positivity)

variable {m : ℕ → ℕ} (hk : 3 ≤ k) (dense : ∀ᶠ n in atTop, n ≤ m n)
  (sparse : (fun n => (m n : ℝ)) =o[atTop] fun n => (n : ℝ) ^ (k - 1))
include hk dense sparse

theorem eventually_le_sparsity {T : ℝ} (hT : 0 < T) : ∀ᶠ n in atTop, T ≤ sparsity k n (m n) := by
  filter_upwards [dense, sparse.def (inv_pos.2 (pow_pos hT (k - 2))), eventually_gt_atTop 0] with n hm small hn
  refine le_of_pow_le_pow_left₀ (n := k - 2) (by omega) (sparsity_nonneg ..) ?_
  rw [sparsity_pow hk, le_div_iff₀ (Nat.cast_pos.2 (by omega)), ← le_inv_mul_iff₀ (by positivity)]
  simpa using small

/-- Random formulas expand. -/
theorem expands : AlmostAll k m fun n Φ => Φ.Expands (sparsity k n (m n) / margin k) (1 + 1 / Real.logb 2 n) := by
  have grows : Tendsto (fun n => sparsity k n (m n) / margin k) atTop atTop := tendsto_atTop.2 fun T =>
    (eventually_le_sparsity hk dense sparse (mul_pos (lt_max_of_lt_right one_pos) margin_pos)).mono fun n h =>
      (le_max_left T 1).trans ((le_div_iff₀ margin_pos).2 h)
  refine RandomCNF.tendsto_expands (k := fun _ => k) one_half_pos grows ?_
  filter_upwards [dense, grows.eventually_ge_atTop 1, eventually_ge_atTop k,
    (by growth : ∀ᶠ n : ℕ in atTop, 2 ≤ Real.logb 2 n)] with n hm hθ hkn hlog
  have hγ : 1 / Real.logb 2 n ≤ 1 / 2 := by gcongr
  have hnγ : (n : ℝ) ^ (1 / Real.logb 2 n) = 2 := by
    rw [one_div, Real.rpow_inv_eq n.cast_nonneg zero_le_two (by positivity),
      Real.rpow_logb two_pos one_lt_two.ne' (Nat.cast_pos.2 (by omega))]
  refine ⟨hkn, by positivity, by linarith [show (3 : ℝ) ≤ k from mod_cast hk], ?_,
    union_bound_le_half hk (by omega) (by omega) hθ (mul_div_cancel₀ _ margin_pos.ne')
      (by positivity) (by linarith) hnγ⟩
  calc _ ≤ 2 * (n / 2 : ℝ) := by gcongr; exacts [by linarith, sparsity_le hk hm, two_le_margin k]
    _ = n := by ring

end Random

open Random in
/-- **Theorem 1.1.** -/
theorem random_formulas : RandomFormulas := by
  intro k hk
  obtain ⟨c, hc, hard⟩ := expanding_formulas
  refine ⟨c / margin k ^ (1 / 10 : ℝ), div_pos hc (Real.rpow_pos_of_pos margin_pos _), fun m dense sparse => ?_⟩
  refine RandomCNF.tendsto_one_mono (k := fun _ => k) (expands hk dense sparse) ?_
  filter_upwards [eventually_le_sparsity hk dense sparse (mul_pos two_pos (margin_pos (k := k))),
    (by growth : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.logb 2 n)] with n ht hlog Φ expanding
  have := sparsity_nonneg k n (m n)
  have exponent : c / margin k ^ (1 / 10 : ℝ) * (sparsity k n (m n) / Real.logb 2 n ^ 3) ^ (1 / 10 : ℝ) =
      c * (sparsity k n (m n) / margin k * (1 / Real.logb 2 n) ^ 3) ^ (1 / 10 : ℝ) := by
    rw [div_mul_eq_mul_div, mul_div_assoc, ← Real.div_rpow (by positivity) margin_pos.le]
    congr 2; ring
  rw [exponent]
  exact hard n _ _ _ ((le_div_iff₀ margin_pos).2 ht) (by positivity) (div_le_one_of_le₀ hlog (by positivity)) expanding

/-- The case of `k = 3` and `n ^ (2 - ε)` clauses, in which `t ≥ n ^ ε`. -/
theorem nearly_quadratic : NearlyQuadratic := by
  intro ε δ hε hε1 hδ
  obtain ⟨c, hc, hard⟩ := random_formulas 3 le_rfl
  have dense : ∀ᶠ n : ℕ in atTop, 3 ≤ n ∧ 2 ^ 3 * n ≤ ⌊(n : ℝ) ^ (2 - ε)⌋₊ := by growth
  refine RandomCNF.tendsto_one_and (RandomCNF.tendsto_unsatisfiable dense) <|
    RandomCNF.tendsto_one_mono (k := fun _ => 3)
      (hard (fun n => ⌊(n : ℝ) ^ (2 - ε)⌋₊) (dense.mono fun n h => by omega) (by growth)) ?_
  have logs_are_small :
      ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (ε / 10 - δ) ≤ c * ((n : ℝ) ^ ε / Real.logb 2 n ^ 3) ^ (1 / 10 : ℝ) := by growth
  filter_upwards [dense, logs_are_small, (by growth : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.logb 2 n)]
    with n hn small hlog Φ needs
  have ht : (n : ℝ) ^ ε ≤ sparsity 3 n ⌊(n : ℝ) ^ (2 - ε)⌋₊ := by
    rw [← pow_one (sparsity ..), sparsity_pow le_rfl, le_div_iff₀ (Nat.cast_pos.2 (by omega))]
    calc _ ≤ (n : ℝ) ^ ε * (n : ℝ) ^ (2 - ε) := by gcongr; exact Nat.floor_le (by positivity)
      _ = _ := by rw [← Real.rpow_add (Nat.cast_pos.2 (by omega))]; simp
  exact needs.1.mono (Real.rpow_le_rpow_of_exponent_le one_le_two (small.trans (by gcongr)))

end DenseCNF
