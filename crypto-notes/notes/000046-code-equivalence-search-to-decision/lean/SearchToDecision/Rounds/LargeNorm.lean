import SearchToDecision.Rounds.Cases
import SearchToDecision.LargeNorm.Count

/-!
# When the norm is large (Lemma 11.12)

If no invariant is noise stable with the parameter `r`, then each of the first few steps divides the standard deviation of every
invariant by `r`. That is fast compared with a variance of `r^(-p)`, so counting would give a common invariant.
-/

noncomputable section
namespace SearchToDecision
open Complexity Filter
open Fintype (card)

variable (F : Type) [Field F] [Fintype F] [Bits F] (A : ℕ)

/-- **Lemma 11.12.** Unless there is a weak solver, a large norm gives noise stability with the parameter `r`, and with no more
marked columns. -/
theorem stable_of_large_norm (hq : 4 ≤ card F) (p : ℕ) : ∃ a D : ℕ, ∀ h : ℕ, ∃ H ≥ h, ∃ ω : ℕ, ∀ᶠ X in hard F A,
    ∀ r : ℕ, ω ≤ r → r ^ a ≤ X.N → X.LargeNorm H X.s p r → X.NoiseStable H (r ^ ω * X.s) D r := by
  obtain ⟨J, K, H₀, count⟩ := no_large_norm F A hq (p := p + 1) (by omega)
  refine ⟨2 * ((p + 1) * J), (p + 1) * J, fun h => ⟨h + H₀, by omega, K + 4, ?_⟩⟩
  filter_upwards [count (h + H₀) (by omega), of_large (large_one_le_s F A),
    of_large (large_length F A (eventually_ge_atTop (h + H₀)))]
    with X count s1 long r hr rN ⟨f, B₀, hf, few, large⟩
  obtain ⟨B, sub, marks⟩ := Finset.exists_superset_card_eq few long
  have r4 : (4 : ℝ) ≤ r := by exact_mod_cast (by omega : 4 ≤ r)
  have centered : 1 / (r : ℝ) ^ (p + 1) ≤ Var (T 1 fun Y => (f Y - 𝔼 Z, f Z) / 2) := by
    have same : (T 1 fun Y => (f Y - 𝔼 Z, f Z) / 2) = fun Y => (T 1 f Y + -𝔼 Z, f Z) / 2 := funext fun Y => by
      rw [T_div_const, T_sub_fun, T_const, sub_eq_add_neg]
    rw [same, Law.variance_div_const, Law.variance_add_const, pow_succ, ← div_div]
    rw [show T 7 f = T 6 (T 1 f) from T_add 6 1 f] at large
    exact div_le_div₀ (Law.variance_nonneg _ _) (large.trans (variance_T_le 6 _)) (by norm_num) (by linarith)
  have power (j : ℕ) : 1 / (r : ℝ) ^ (2 * ((p + 1) * j)) ≤ ((Var (T 1 fun Y => (f Y - 𝔼 Z, f Z) / 2)) ^ 2) ^ j := by
    grw [← centered, ← pow_mul, mul_left_comm, pow_mul (r : ℝ), ← one_div_pow]
  by_contra unstable
  refine count _ B _ (hf.mark sub).center marks (by simp [Law.ex_div_const, Law.ex_sub]) rfl
    ((one_div_le_one_div_of_le (by positivity) (by exact_mod_cast rN)).trans (power J)) fun j le y C hy few => ?_
  have cost : (K : ℝ) ≤ r ^ (K + 4) := by exact_mod_cast (by omega : K ≤ r).trans (Nat.le_self_pow (by omega) r)
  exact le_trans (not_lt.1 fun stable => unstable (Setting.NoiseStable.more_steps
    ⟨y, C, hy.mono (by gcongr), few, stable⟩ (by omega) (Nat.mul_le_mul_left _ le))) (power j)

end SearchToDecision
