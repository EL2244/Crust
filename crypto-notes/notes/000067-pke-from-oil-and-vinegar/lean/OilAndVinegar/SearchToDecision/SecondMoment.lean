import Shared.Probability.Basic

/-!
# A second-moment bound (Section 6.2, "Almost all lists d")

A random process turns `d` into `ω`, using a seed `N` and further coins. For uniform `d` the result is uniform whatever
the seed is, and `d` can be recovered from the result as `φ N ω`. If `φ N ω` and `φ N' ω` are independent for almost all
pairs of seeds, then for almost every fixed `d` an event has about the same probability as it has for a uniform `ω`.
-/

noncomputable section
namespace OilAndVinegar.Search

variable {Seed D Coins Ω : Type} [Finite Seed] [Nonempty Seed] [Finite D] [Nonempty D] [Finite Coins] [Nonempty Coins]
  [Finite Ω] [Nonempty Ω] (φ : Seed → Ω → D)

/-- For uniform `ω`, the values `φ N ω` and `φ N' ω` are independent and uniform. -/
def Unrelated (N N' : Seed) : Prop := (law fun ω => (φ N ω, φ N' ω)) = unif (D × D)

/-- The fraction of the pairs of seeds for which this fails. -/
def relatedPairs : ℝ := (unif (Seed × Seed)).pr fun seeds => ¬Unrelated φ seeds.1 seeds.2

/-- A function of mean zero has a small average over the points `φ N ω`, since only related pairs are correlated. -/
theorem ex_average_sq_le (uniform : ∀ N, law (φ N) = unif D) {χ : D → ℝ} (centered : (unif D).ex χ = 0) :
    ((unif Ω).ex fun ω => ((unif Seed).ex fun N => χ (φ N ω)) ^ 2) ≤ relatedPairs φ * (unif D).ex (χ · ^ 2) := by
  classical
  have correlation (N N' : Seed) : ((unif Ω).ex fun ω => χ (φ N ω) * χ (φ N' ω)) ≤
      if ¬Unrelated φ N N' then (unif D).ex (χ · ^ 2) else 0 := by
    by_cases unrelated : Unrelated φ N N'
    · rw [ex_unif_comp unrelated fun d => χ d.1 * χ d.2, ← unif_prod_unif, Law.ex_prod_mul]
      simp [centered, unrelated]
    · calc _ ≤ (unif Ω).ex fun ω => (χ (φ N ω) ^ 2 + χ (φ N' ω) ^ 2) / 2 :=
            Law.ex_mono _ fun ω => by linarith [two_mul_le_add_sq (χ (φ N ω)) (χ (φ N' ω))]
        _ = _ := by
          rw [Law.ex_div_const, Law.ex_add, ex_unif_comp (uniform N) (χ · ^ 2), ex_unif_comp (uniform N') (χ · ^ 2)]
          simp [unrelated]
  calc _ = (unif (Seed × Seed)).ex fun seeds => (unif Ω).ex fun ω => χ (φ seeds.1 ω) * χ (φ seeds.2 ω) := by
        rw [Law.ex_comm]
        simp only [ex_unif_pair, Law.ex_const_mul, Law.ex_mul_const, sq]
    _ ≤ (unif (Seed × Seed)).ex fun seeds => if ¬Unrelated φ seeds.1 seeds.2 then (unif D).ex (χ · ^ 2) else 0 :=
        Law.ex_mono _ fun seeds => correlation seeds.1 seeds.2
    _ = _ := by rw [Law.ex_ite, mul_zero, add_zero, relatedPairs]

variable (process : Seed → D → Coins → Ω) (recovers : ∀ N d c, φ N (process N d c) = d)
  (uniform : ∀ N (ψ : Ω → ℝ), ((unif D).ex fun d => (unif Coins).ex fun c => ψ (process N d c)) = (unif Ω).ex ψ)
include recovers uniform

/-- If `ψ` has mean zero and values in `[-1, 1]`, then its mean given `d` has a small second moment. -/
theorem ex_mean_given_sq_le {ψ : Ω → ℝ} (centered : (unif Ω).ex ψ = 0) (bounded : ∀ ω, ψ ω ^ 2 ≤ 1) :
    ((unif D).ex fun d => ((unif Seed).ex fun N => (unif Coins).ex fun c => ψ (process N d c)) ^ 2) ≤
      relatedPairs φ := by
  let χ (d : D) : ℝ := (unif Seed).ex fun N => (unif Coins).ex fun c => ψ (process N d c)
  let W : ℝ := (unif D).ex (χ · ^ 2)
  let average (ω : Ω) : ℝ := (unif Seed).ex fun N => χ (φ N ω)
  have φ_uniform (N : Seed) : law (φ N) = unif D := by
    ext f
    simpa only [ex_law, recovers, Law.ex_const] using (uniform N fun ω => f (φ N ω)).symm
  have χ_centered : (unif D).ex χ = 0 := by
    rw [Law.ex_comm]
    simp only [uniform, centered, Law.ex_const]
  -- The second moment is the correlation of `ψ` with the average of `χ`.
  have W_eq : W = (unif Ω).ex fun ω => average ω * ψ ω := calc
    _ = (unif Seed).ex fun N => (unif D).ex fun d => (unif Coins).ex fun c => χ d * ψ (process N d c) := by
      rw [Law.ex_comm]
      simp only [W, sq, Law.ex_const_mul, χ]
    _ = (unif Seed).ex fun N => (unif Ω).ex fun ω => χ (φ N ω) * ψ ω :=
      Law.ex_congr _ fun N => by simpa only [recovers] using uniform N fun ω => χ (φ N ω) * ψ ω
    _ = _ := by
      rw [Law.ex_comm]
      simp only [average, Law.ex_mul_const]
  -- The Cauchy–Schwarz inequality bounds it in terms of itself.
  have W_sq : W ^ 2 ≤ relatedPairs φ * W := calc
    _ ≤ (unif Ω).ex (average · ^ 2) * (unif Ω).ex (ψ · ^ 2) := W_eq ▸ Law.ex_mul_sq_le ..
    _ ≤ (unif Ω).ex (average · ^ 2) :=
      mul_le_of_le_one_right (Law.ex_nonneg _ _ fun _ => sq_nonneg _) (Law.ex_le_const _ bounded)
    _ ≤ _ := ex_average_sq_le φ φ_uniform χ_centered
  show W ≤ _
  rcases le_or_gt W 0 with small | positive
  · exact small.trans (Law.pr_nonneg ..)
  · exact le_of_mul_le_mul_right (sq W ▸ W_sq) positive

/-- **The probability of an event hardly depends on `d`.** -/
theorem variance_pr_given_le (E : Ω → Prop) :
    ((unif D).ex fun d => (((unif Seed).ex fun N => (unif Coins).pr fun c => E (process N d c)) - (unif Ω).pr E) ^ 2) ≤
      relatedPairs φ := by
  classical
  have bound := ex_mean_given_sq_le φ process recovers uniform (ψ := fun ω => (if E ω then 1 else 0) - (unif Ω).pr E)
    (by rw [Law.ex_sub, Law.ex_const, Law.pr_eq, sub_self])
    fun ω => by split_ifs <;> nlinarith only [(unif Ω).pr_nonneg E, (unif Ω).pr_le_one E]
  simpa only [Law.ex_sub, Law.ex_const, Law.pr_eq] using bound

end OilAndVinegar.Search
