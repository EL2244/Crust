import FunctionInversion.Intersections.LightRuns
import FunctionInversion.Intersections.Merging

/-!
# Segments that follow must merge

A segment *follows* when it reads a value and also queries points of the run of that value. Plant the same value `y` in
every segment. Those that follow all crowd into the `L` points of the run of `y`, so by the Cauchy–Schwarz inequality
they share many points with each other. `Merging.lean` shows that segments of small overlap do not.
-/

noncomputable section
namespace FunctionInversion
open Finset Function

variable [Parameters] [Setting] (ρ : Assignment U Y)

/-- The number of pairs of points `x`, `x'` of the transcript such that `x'` lies in the light run for `x`. This is at
least the paper's `F_a`, which also asks that `x` precede `x'`. -/
def followingPairs (e : Location) (g : U → Y) : ℝ := ∑ x ∈ σ ρ e g, (#(σ ρ e g ∩ lightRun ρ (g x) g) : ℝ)

variable {m : ℕ} (e : Fin (m + 1) → Location)

/-- Planting `y` on the segment does not change the run of `y`, unless that run meets the segment. -/
theorem planted_followingPairs_le (a : Fin (m + 1)) (g : U → Y) (y : Y) :
    ∑ x ∈ σ ρ (e a) g, χ ρ e a (update g x y) * #(σ ρ (e a) (update g x y) ∩ lightRun ρ y (update g x y)) ≤
      𝟙[Meets (lightRun ρ y g) (σ ρ (e a) g)] * (t * t) + ∑ z ∈ lightRun ρ y g, visits ρ e a g y z := by
  by_cases meets : Meets (lightRun ρ y g) (σ ρ (e a) g)
  · rw [ind_pos meets, one_mul]
    exact le_add_of_le_of_nonneg
      (sum_le_mul (Nat.cast_le.2 (card_σ ρ _ g)) t_pos.le fun x _ => ind_mul_le t_pos.le fun _ => card_σ_inter ..)
      (sum_nonneg fun z _ => sum_nonneg fun x _ => mul_nonneg (ind_nonneg _) (ind_nonneg _))
  · simp only [ind_neg meets, zero_mul, zero_add, visits]
    rw [sum_comm]
    refine sum_le_sum fun x hx => ?_
    rw [(lightRun_adaptive ρ y).on_update fun h => meets (not_disjoint_iff.2 ⟨x, h, hx⟩), ← mul_sum, sum_ind,
      filter_mem_eq_inter, inter_comm]

/-- **Step 1 of Lemma 7.3.** Following is visiting the run of the planted value. -/
theorem followingPairs_le_visits (a : Fin (m + 1)) :
    𝐄 g : U → Y, χ ρ e a g * followingPairs ρ (e a) g ≤
      1 + 𝐄 g : U → Y, 𝐄 y : Y, ∑ z ∈ lightRun ρ y g, visits ρ e a g y z := by
  have rarely : (𝐄 g : U → Y, Pr[y : Y | Meets (lightRun ρ y g) (σ ρ (e a) g)]) * (t * t) ≤ 1 :=
    calc _ ≤ t / (L : ℝ) ^ 5 * (t * t) :=
          mul_le_mul_of_nonneg_right (pr_lightRun_meets_adaptive ρ (σ_adaptive ρ _) (card_σ ρ _)) (mul_self_nonneg _)
      _ = (t : ℝ) ^ 3 / (L : ℝ) ^ 5 := by ring
      _ ≤ 1 := (div_le_one (pow_pos L_pos 5)).2
          ((pow_le_pow_left₀ t_pos.le t_le_L 3).trans (pow_le_pow_right₀ one_le_L (by norm_num)))
  have plant := (σ_adaptive ρ (e a)).ex_sum_update fun x g => χ ρ e a g * #(σ ρ (e a) g ∩ lightRun ρ (g x) g)
  simp only [update_self, ← mul_sum] at plant
  refine plant.ge.trans ((Law.ex_mono _ fun g => Law.ex_mono _ (planted_followingPairs_le ρ e a g)).trans ?_)
  simp only [Law.ex_add, Law.ex_mul_const]
  exact add_le_add rarely le_rfl

/-- The segments visit the run of the planted value only `√(L G)` times, by the Cauchy–Schwarz inequality. -/
theorem visits_to_lightRun_sq_le (many : m₀ ≤ m) :
    (𝐄 a : Fin (m + 1), 𝐄 g : U → Y, 𝐄 y : Y, ∑ z ∈ lightRun ρ y g, visits ρ e a g y z) ^ 2 ≤
      L * (9 * ((P : ℝ) ^ 9 * t * L)) :=
  calc _ = (𝐄 g : U → Y, 𝐄 y : Y, ∑ z ∈ lightRun ρ y g, 𝐄 a : Fin (m + 1), visits ρ e a g y z) ^ 2 := by
        simp only [(unif (Fin (m + 1))).ex_comm (unif Y), (unif (Fin (m + 1))).ex_comm (unif (U → Y)), Law.ex_sum]
    _ ≤ 𝐄 g : U → Y, 𝐄 y : Y, (∑ z ∈ lightRun ρ y g, 𝐄 a : Fin (m + 1), visits ρ e a g y z) ^ 2 :=
        (Law.ex_sq_le _ _).trans (Law.ex_mono _ fun g => Law.ex_sq_le _ _)
    _ ≤ 𝐄 g : U → Y, 𝐄 y : Y, L * ∑ z, (𝐄 a : Fin (m + 1), visits ρ e a g y z) ^ 2 :=
        Law.ex_mono _ fun g => Law.ex_mono _ fun y => sq_sum_le_card_mul_sum_sq.trans <|
          mul_le_mul (Nat.cast_le.2 (card_lightRun ρ y g))
            (sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _)
            (sum_nonneg fun _ _ => sq_nonneg _) L_pos.le
    _ ≤ _ := by
        simp only [Law.ex_const_mul]
        exact mul_le_mul_of_nonneg_left (visits_second_moment ρ e many) L_pos.le

/-- **Lemma 7.3.** Segments of small overlap follow at few pairs of points. -/
theorem few_followingPairs (many : m₀ ≤ m) :
    𝐄 a : Fin (m + 1), 𝐄 g : U → Y, χ ρ e a g * followingPairs ρ (e a) g ≤ (P : ℝ) ^ 5 * L * √(t : ℝ) := by
  have square : ((P : ℝ) ^ 5 * L * √(t : ℝ) / 2) ^ 2 = (P : ℝ) ^ 708 / 4 := by
    rw [div_pow, mul_pow, Real.sq_sqrt t_pos.le, cast_t, cast_L]; ring
  have le_half {x : ℝ} (h : x ^ 2 ≤ (P : ℝ) ^ 708 / 4) : x ≤ (P : ℝ) ^ 5 * L * √(t : ℝ) / 2 :=
    le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (h.trans square.ge)
  have error := le_half (x := 1) (by linarith only [mul_pow_le_pow (c := 4) (by norm_num) (by norm_num : 0 < 708)])
  have main := le_half <| (visits_to_lightRun_sq_le ρ e many).trans <| by
    rw [cast_t, cast_L]
    linarith only [mul_pow_le_pow (c := 36) (by norm_num) (by norm_num : 707 < 708)]
  refine (Law.ex_mono _ (followingPairs_le_visits ρ e)).trans ?_
  rw [Law.ex_add, Law.ex_const]
  exact (add_le_add error main).trans_eq (add_halves _)

end FunctionInversion
