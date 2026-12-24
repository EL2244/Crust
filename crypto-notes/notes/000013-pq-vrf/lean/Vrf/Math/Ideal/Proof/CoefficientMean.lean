import Vrf.Math.Ideal.Proof.CoefficientTop
/-! # The expectation form of the H-coefficient method -/
noncomputable section
namespace Vrf.Ideal
open Common Classical Function
open scoped ENNReal
variable {Z X Ω₀ Ω₁ : Type} {R : Z → Type}

theorem mean_fixed_not {Ω : Type} (μ : PMF Ω) (g : Ω → (z : Z) → R z) (D : Prog Z R Prop) :
    (mean μ fun ω => mean (fixed (g ω) D) fun a => ind (¬ a)).toReal =
      1 - (mean μ fun ω => mean (fixed (g ω) D) ind).toReal := by
  rw [eq_sub_iff_add_eq', ← ENNReal.toReal_add (mean_ne_top _ fun _ => mean_le_one _ ind_le_one)
    (mean_ne_top _ fun _ => mean_ind_le_one _ _), ← mean_add]
  have : ∀ ω, mean (fixed (g ω) D) ind + mean (fixed (g ω) D) (fun a => ind (¬ a)) = 1 :=
    fun ω => mean_ind_add_not _ id
  simp [this]

/-- The expectation form, with a loss `φ` that may read the whole state of the second world. -/
theorem expectation_state (μ₀ : PMF Ω₀) (μ₁ : PMF Ω₁) (g₀ : Ω₀ → (z : Z) → R z) (g₁ : Ω₁ → (z : Z) → R z)
    (φ : Transcript R → Ω₁ → ℝ≥0∞)
    (h : ∀ τ, mean μ₁ (fun ω => ind (Agrees (g₁ ω) τ) * (1 - φ τ ω)) ≤ mean μ₀ fun ω => ind (Agrees (g₀ ω) τ))
    (D : Prog Z R Prop) :
    ENNReal.ofReal |(mean μ₀ fun ω => mean (fixed (g₀ ω) D) ind).toReal -
      (mean μ₁ fun ω => mean (fixed (g₁ ω) D) ind).toReal| ≤
      mean μ₁ fun ω => mean (fixed (g₁ ω) (transcript D)) fun r => φ r.2 ω := by
  by_cases ht : (mean μ₁ fun ω => mean (fixed (g₁ ω) (transcript D)) fun r => φ r.2 ω) = ⊤
  · rw [ht]; exact le_top
  refine ENNReal.ofReal_le_of_le_toReal ?_
  have key : ∀ E : Prop → Prop, (mean μ₁ fun ω => mean (fixed (g₁ ω) D) fun a => ind (E a)).toReal ≤
      (mean μ₀ fun ω => mean (fixed (g₀ ω) D) fun a => ind (E a)).toReal +
      (mean μ₁ fun ω => mean (fixed (g₁ ω) (transcript D)) fun r => φ r.2 ω).toReal := fun E => by
    refine toReal_le_add (mean_ne_top _ fun _ => mean_ind_le_one _ _) ht ?_
    simp only [mean_fixed _ D, run_nil]
    calc _ ≤ (mean μ₁ fun ω => mean (run (g₁ ω) D []) fun r => (1 - φ r.2 ω) * ind (E r.1)) +
          mean μ₁ fun ω => mean (run (g₁ ω) D []) fun r => φ r.2 ω := by
          rw [← mean_add]; refine mean_mono _ fun ω _ => ?_
          rw [← mean_add]; refine mean_mono _ fun r _ => ?_
          by_cases c : E r.1
          · rw [ind_pos c, mul_one]; exact le_tsub_add
          · rw [ind_neg c]; exact zero_le
      _ ≤ _ := by
          gcongr
          rw [mean_run, mean_run]
          refine ENNReal.tsum_le_tsum fun r => ?_
          simp only [← mul_assoc, mean_mul_const]
          simp only [mul_assoc]
          exact mul_le_mul_right (mul_le_mul_left (h r.2) _) _
  have k1 := key id
  have k2 := key Not
  rw [mean_fixed_not, mean_fixed_not] at k2
  simp only [id] at k1
  rw [abs_le]; constructor <;> linarith

/-- **The expectation method.** Two worlds on the same calls, each with a further value that the analysis adds to the transcript. If each
pair of transcript and value is at least `1 - φ τ x` times as likely in the first world as in the second, the advantage
is at most the mean of `φ` in the second world. A bad pair is one with `φ = 1`. -/
theorem expectation (μ₀ : PMF Ω₀) (μ₁ : PMF Ω₁) (g₀ : Ω₀ → (z : Z) → R z) (g₁ : Ω₁ → (z : Z) → R z)
    (r₀ : Ω₀ → X) (r₁ : Ω₁ → X) (φ : Transcript R → X → ℝ≥0∞)
    (h : ∀ τ x, (1 - φ τ x) * μ₁.toOuterMeasure {ω | Agrees (g₁ ω) τ ∧ r₁ ω = x}
      ≤ μ₀.toOuterMeasure {ω | Agrees (g₀ ω) τ ∧ r₀ ω = x}) (D : Prog Z R Prop) :
    ENNReal.ofReal |World.Pr ⟨Z, R, Ω₀, μ₀, g₀⟩ (fun _ => D) - World.Pr ⟨Z, R, Ω₁, μ₁, g₁⟩ fun _ => D| ≤
      mean μ₁ fun ω => mean (fixed (g₁ ω) (transcript D)) fun r => φ r.2 (r₁ ω) := by
  simp only [World.pr_eq]
  refine expectation_state μ₀ μ₁ g₀ g₁ (fun τ ω => φ τ (r₁ ω)) (fun τ => ?_) D
  have split : ∀ {Ω : Type} (μ : PMF Ω) (r : Ω → X) (F : Ω → ℝ≥0∞),
      mean μ F = ∑' x, mean μ fun ω => F ω * ind (r ω = x) := fun μ r F => by
    simp only [mean]; rw [ENNReal.tsum_comm]
    refine tsum_congr fun ω => ?_
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, tsum_eq_single (r ω) fun x hx => ind_neg fun e => hx e.symm]; simp
  rw [split μ₁ r₁, split μ₀ r₀]
  refine ENNReal.tsum_le_tsum fun x => ?_
  have := h τ x
  rw [← mean_ind, ← mean_ind, ← mean_mul] at this
  simp only [← ind_and]
  refine le_trans (mean_mono _ fun ω _ => ?_) this
  by_cases c : r₁ ω = x
  · subst c; simp [mul_comm]
  · simp [c]

end Vrf.Ideal
