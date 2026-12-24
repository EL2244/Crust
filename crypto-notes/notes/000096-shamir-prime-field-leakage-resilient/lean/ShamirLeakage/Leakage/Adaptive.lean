import ShamirLeakage.Leakage.DecisionTrees
import ShamirLeakage.Leakage.ProductSets

/-!
# Adaptive leakage (Theorem 8.5)

Whichever parties are corrupted, the other shares are a word of a coset, which is spread evenly over product sets. That
is all that the argument about decision trees asks for.
-/

namespace ShamirLeakage

open Finset Real Resilience

/-- Step 3 of the proof of Theorem 8.5. -/
theorem Resilience.fillsProductSets_shamir {F : Type} [Field F] [Fintype F] {n t θ k : ℕ} {z : Fin n → F} {ε δ : ℝ}
    (hz : ValidPoints z) (room : k + θ < t) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (even : ∀ v y : Fin n → F, (∀ i, v i ≠ 0) → ∀ B, δ ≤ densityOn univ B →
      (1 - ε) * densityOn univ B ≤ (grsCoset k z v y).pr fun x => ∀ i, B i (x i)) :
    FillsProductSets (shamir t z) θ ε δ := by
  classical
  intro s Θ B few
  obtain ⟨v, hv, redraw⟩ := shamir_redraw (k := k) (t := t) (Θ := Θ) hz (by omega)
  set rest := fun i x => i ∈ Θ ∨ B i x
  have split : densityOn univ B = densityOn Θ B * densityOn univ rest := by
    rw [densityOn, densityOn, densityOn, ← univ_inter Θ, ← prod_ite_mem, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by by_cases h : i ∈ Θ <;> simp [rest, h, Law.pr_true]
  have corrupted : (shamir t z s).pr (fun y => ∀ i ∈ Θ, B i (y i)) = densityOn Θ B := by
    rw [densityOn, ← prod_coe_sort Θ, ← Law.pr_pi_forall (fun _ : Θ => unif F), ← unif_pi,
      ← shamir_restrict hz (t := t) (by omega) s, Law.pr_map]
    exact Law.pr_congr _ fun y => by simp
  calc _ = (shamir t z s).ex fun y => (if ∀ i ∈ Θ, B i (y i) then 1 else 0) * ((1 - ε) * densityOn univ rest - δ) := by
        rw [Law.ex_mul_const, ← Law.pr_eq, corrupted, split]
        ring
    _ ≤ (shamir t z s).ex fun y => (grsCoset k z v y).pr fun x => ∀ i, B i (if i ∈ Θ then y i else x i) := by
      refine Law.ex_mono _ fun y => ?_
      split_ifs with mem
      · refine le_trans ?_ (Law.pr_mono _ (E := fun x => ∀ i, rest i (x i)) fun x h i => ?_)
        · obtain dense | thin := le_or_gt δ (densityOn univ rest)
          · linarith [even v y hv rest dense]
          · exact le_trans (by linarith [mul_nonneg hε (densityOn_nonneg univ rest)]) (Law.pr_nonneg _ _)
        · split_ifs with hi
          exacts [mem i hi, (h i).resolve_left hi]
      · simpa using Law.pr_nonneg _ _
    _ = _ := by
      conv_rhs => rw [redraw s]
      simp only [Law.pr_bind, Law.pr_map]

/-- **Theorem 8.5.** -/
theorem adaptive_leakage : AdaptiveLeakage := by
  classical
  obtain ⟨a, even⟩ := product_sets
  refine ⟨a + 1, fun n t θ k d C le dealer pos steps hC hk p _ z hz => ?_⟩
  have large : (C + 1) * 2 ^ (a * d) ≤ logb 2 k :=
    calc _ ≤ C * 2 * 2 ^ (a * d) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = C * 2 ^ (a * d + 1) := by ring
      _ ≤ _ := le_trans (by gcongr; exacts [one_le_two, by linarith [one_le_steps (by omega) steps]]) hk
  refine (fillsProductSets_shamir (k := k) (ε := exp (-k / (3 * 16 ^ (C + 1)))) (δ := 2 ^ (-((C + 1) * k))) hz
    (by omega) (exp_pos _).le (by positivity) fun v y hv B dense => ?_).adaptivelyResilient (by positivity)
    (by positivity) ?_
  · simp only [densityOn, pr_unif, ZMod.card] at dense ⊢
    have := (abs_le.1 (even n k d (C + 1) pos (by omega) steps (by linarith) large p (lt_of_validPoints hz)
      z v y hz.1 hv (fun i => {x | B i x}) dense)).1
    simp only [mem_filter, mem_univ, true_and] at this
    linarith
  · have sixteen : (1 : ℝ) ≤ 16 ^ C := one_le_rpow (by norm_num) (by linarith)
    have rare : 2⁻¹ ^ k ≤ exp (-k / (48 * 16 ^ C)) :=
      pow_le_exp (by norm_num) (by linarith [inv_anti₀ two_pos (by linarith : (2 : ℝ) ≤ 48 * 16 ^ C)]) k
    rw [← rpow_add two_pos, show C * k + -((C + 1) * k) = -k by ring, rpow_neg zero_le_two, rpow_natCast, ← inv_pow,
      show (3 * 16 ^ (C + 1) : ℝ) = 48 * 16 ^ C by rw [rpow_add (by norm_num), rpow_one]; ring]
    linarith [exp_pos (-k / (48 * 16 ^ C))]

end ShamirLeakage
