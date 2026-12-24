import Vrf.Math.Ideal.Proof.CoefficientRun
/-! # The H-coefficient method -/
noncomputable section
namespace Vrf.Ideal
open Common Classical Function
open scoped ENNReal
variable {Z α : Type} {R : Z → Type}

theorem World.pr_eq (W : World) (p : W.Ω → Prog W.Z W.R Prop) :
    W.Pr p = (mean W.μ fun ω => mean (fixed (W.g ω) (p ω)) ind).toReal := by
  rw [World.Pr, ← mean_ind_true, mean_bind]
theorem World.pr_nonneg (W : World) (p) : 0 ≤ W.Pr p := ENNReal.toReal_nonneg
theorem World.pr_le_one (W : World) (p) : W.Pr p ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact PMF.coe_le_one _ _)

private theorem side {a₀ a₁ gd b : ℝ≥0∞} {ε : ℝ} (hε : 0 ≤ ε) (h₀ : a₀ ≤ 1) (hg : gd ≤ 1) (hb : b ≤ 1)
    (h : .ofReal (1 - ε) * gd ≤ a₀) (h' : a₁ ≤ gd + b) : a₁.toReal - a₀.toReal ≤ ε + b.toReal := by
  have t : ∀ {x : ℝ≥0∞}, x ≤ 1 → x ≠ ⊤ := fun h => ne_top_of_le_ne_top ENNReal.one_ne_top h
  have e1 := toReal_le_add (t hg) (t hb) h'
  have e2 := ENNReal.toReal_mono (t h₀) h
  have e3 : gd.toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hg)
  have e4 : 0 ≤ gd.toReal := ENNReal.toReal_nonneg
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal'] at e2
  nlinarith [le_max_left (1 - ε) 0]

/-- The method with a bad event that may read the whole state of the second world. -/
theorem coefficient_state {Ω₀ Ω₁ : Type} (μ₀ : PMF Ω₀) (μ₁ : PMF Ω₁) (g₀ : Ω₀ → (z : Z) → R z) (g₁ : Ω₁ → (z : Z) → R z)
    (Bad : Transcript R → Ω₁ → Prop) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ τ, .ofReal (1 - ε) * mean μ₁ (fun ω => ind (Agrees (g₁ ω) τ ∧ ¬ Bad τ ω)) ≤
      mean μ₀ fun ω => ind (Agrees (g₀ ω) τ)) (D : Prog Z R Prop) :
    |(mean μ₀ fun ω => mean (fixed (g₀ ω) D) ind).toReal - (mean μ₁ fun ω => mean (fixed (g₁ ω) D) ind).toReal| ≤
      ε + (mean μ₁ fun ω => mean (run (g₁ ω) D []) fun r => ind (Bad r.2 ω)).toReal := by
  have key : ∀ E : Prop → Prop, (mean μ₁ fun ω => mean (fixed (g₁ ω) D) fun a => ind (E a)).toReal -
      (mean μ₀ fun ω => mean (fixed (g₀ ω) D) fun a => ind (E a)).toReal ≤
      ε + (mean μ₁ fun ω => mean (run (g₁ ω) D []) fun r => ind (Bad r.2 ω)).toReal := fun E => by
    simp only [mean_fixed]
    refine side hε (mean_le_one _ fun _ => mean_ind_le_one _ _) (mean_le_one _ fun _ => mean_le_one _ fun _ => ?_)
      (mean_le_one _ fun _ => mean_ind_le_one _ _) (good_le μ₀ μ₁ g₀ g₁ Bad _ h D fun a => ind (E a)) ?_
    · rw [← ind_and]; exact ind_le_one _
    · rw [← mean_add]; refine mean_mono _ fun ω _ => ?_
      rw [← mean_add]; refine mean_mono _ fun r _ => ?_
      rw [← ind_and]; exact (ind_mono (by tauto)).trans (ind_or_le _ _)
  have neg : ∀ {Ω : Type} (μ : PMF Ω) (g : Ω → (z : Z) → R z),
      (mean μ fun ω => mean (fixed (g ω) D) fun a => ind (¬ a)).toReal =
        1 - (mean μ fun ω => mean (fixed (g ω) D) ind).toReal := fun μ g => by
    rw [eq_sub_iff_add_eq', ← ENNReal.toReal_add (mean_ne_top _ fun _ => mean_le_one _ ind_le_one)
      (mean_ne_top _ fun _ => mean_ind_le_one _ _), ← mean_add]
    have : ∀ ω, mean (fixed (g ω) D) ind + mean (fixed (g ω) D) (fun a => ind (¬ a)) = 1 :=
      fun ω => mean_ind_add_not _ id
    simp [this]
  have k1 := key id
  have k2 := key Not
  rw [neg, neg] at k2
  simp only [id] at k1
  rw [abs_le]; constructor <;> linarith

theorem coefficient : Coefficient := by
  intro Z R Ω₀ Ω₁ X μ₀ μ₁ g₀ g₁ r₀ r₁ Bad ε hε h D
  simp only [World.pr_eq, Hop.fixed_map, mean_map, run_nil]
  refine coefficient_state μ₀ μ₁ g₀ g₁ (fun τ ω => Bad τ (r₁ ω)) hε (fun τ => ?_) D
  have split : ∀ {Ω : Type} (μ : PMF Ω) (r : Ω → X) (E : Ω → Prop),
      mean μ (fun ω => ind (E ω)) = ∑' x, mean μ fun ω => ind (E ω ∧ r ω = x) := fun μ r E => by
    simp only [mean]; rw [ENNReal.tsum_comm]
    refine tsum_congr fun ω => ?_
    rw [ENNReal.tsum_mul_left, tsum_eq_single (r ω) fun x hx => ind_neg fun e => hx e.2.symm]; simp
  rw [split μ₁ r₁, split μ₀ r₀, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun x => ?_
  by_cases hb : Bad τ x
  · rw [(mean_ind_eq_zero _ _).2 fun ω _ e => e.1.2 (e.2 ▸ hb)]; simp
  · have := h τ x hb
    rw [← mean_ind, ← mean_ind] at this
    rw [← ENNReal.ofReal_toReal (mean_ind_ne_top μ₀ _)]
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal this)
    rw [mul_comm (1 - ε), ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (mean_ind_ne_top _ _), mul_comm]
    gcongr; exact mean_ind_mono _ fun ω _ e => ⟨e.1.1, e.2⟩

end Vrf.Ideal
