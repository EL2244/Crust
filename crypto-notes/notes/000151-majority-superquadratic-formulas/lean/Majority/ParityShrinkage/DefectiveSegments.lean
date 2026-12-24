import Majority.ParityShrinkage.Defects
import Majority.ParityShrinkage.Parameters

/-!
# Defective segments cost little

Lemma 13.6. A segment is defective if the restriction of one of its members is not in 𝒦. It then costs no more than its
ordinary restricted size. That has a bounded second moment, so a rare event contributes little to its mean.

As a result, to bound any measure of the restricted formula we need only look at segments whose members are all in 𝒦.
-/

namespace Majority
open Complexity

variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℝ} {μ : BoolFn ι → ℝ}

/-- A segment that is not defective: all its tests restrict to functions in 𝒦. -/
def Intact (ms : List (Member ι)) (ρ : Restriction ι) : Prop := ∀ m ∈ ms, Simple (m.test ↾ ρ)

theorem pr_not_intact_le (ms : List (Member ι)) : ((ℛ ι p).pr fun ρ => ¬Intact ms ρ) ≤ ∑ₗ m ∈ ms, failure p m.formula.eval := by
  refine le_trans (Law.pr_mono _ fun ρ bad => ?_) (pr_exists_le_listSum _ fun (m : Member ι) ρ => ¬Simple (m.formula.eval ↾ ρ))
  refine by_contra fun none => bad fun m hm => ?_
  have h : Simple (m.formula.eval ↾ ρ) := by_contra fun e => none ⟨m, hm, e⟩
  change Simple fun x => (m.formula.eval ↾ ρ) x == m.label
  cases m.label
  · simpa using h.not
  · simpa using h

/-- Equation (13.1): the second moment of the restricted size of a segment. -/
theorem ex_L_segment_sq_le (h0 : 0 < p) (h1 : p ≤ 1) {W : ℝ} (hW : 1 ≤ W) {ms : List (Member ι)}
    (size : ∑ₗ m ∈ ms, m.formula.size ≤ 2 * (W / p ^ 2)) (b : Bool) :
    ((ℛ ι p).ex fun ρ => (L (path ms (fun _ => b) ↾ ρ) : ℝ) ^ 2) ≤ 7 * C₀ * W ^ 2 := by
  have hC := one_le_C₀
  have small : p ^ 2 * L (path ms fun _ => b) ≤ 2 * W := by
    rw [← le_div_iff₀' (by positivity), mul_div_assoc]
    refine (isMeasure_L.decisionList_le_sum _ _).trans ?_
    rw [isMeasure_L.const b, zero_add]
    exact (List.sum_le_sum fun m _ => Member.L_test_le m).trans size
  generalize path ms (fun _ => b) = g at *
  calc _ ≤ (ℛ ι p).ex fun ρ => 1 + if 2 ≤ L (g ↾ ρ) then (L (g ↾ ρ) : ℝ) ^ 2 else 0 := Law.ex_mono _ fun ρ => by
          obtain h | h | h : L (g ↾ ρ) = 0 ∨ L (g ↾ ρ) = 1 ∨ 2 ≤ L (g ↾ ρ) := by omega
          all_goals simp [h]
    _ ≤ 1 + C₀ * (2 * W) * (1 + 2 * W) := by
          rw [Law.ex_add, Law.ex_const]
          exact add_le_add le_rfl ((ex_L_restrict_sq_le h0 h1 g).trans (by gcongr))
    _ ≤ _ := by nlinarith [one_le_mul_of_one_le_of_one_le hC hW]

/-- If an intact segment adds at most `Y` to a measure, then on average a segment adds little more. -/
theorem ex_segment_le (hμ : IsMeasure μ) (hL : ∀ f, μ f ≤ L f) (h0 : 0 < p) (h1 : p ≤ 1) {η W : ℝ} (hη : 0 < η) (hW : 1 ≤ W)
    {ms : List (Member ι)} (size : ∑ₗ m ∈ ms, m.formula.size ≤ 2 * (W / p ^ 2)) (f : BoolFn ι) {Y : Restriction ι → ℝ}
    (hY : ∀ ρ, 0 ≤ Y ρ) (intact : ∀ ρ, Intact ms ρ → μ (path ms f ↾ ρ) ≤ μ (f ↾ ρ) + Y ρ) :
    ((ℛ ι p).ex fun ρ => μ (path ms f ↾ ρ)) ≤
      ((ℛ ι p).ex fun ρ => μ (f ↾ ρ)) + (ℛ ι p).ex Y + W / η * (∑ₗ m ∈ ms, failure p m.formula.eval) + 14 * C₀ * η * W := by
  classical
  have W0 : 0 < W := by linarith
  have am_gm (x : ℝ) : x ≤ η / W * x ^ 2 + W / η / 4 := by
    have h : 0 ≤ η / W * (x - W / η / 2) ^ 2 := by positivity
    exact sub_nonneg.1 (h.trans_eq (by field_simp; ring))
  calc _ ≤ (ℛ ι p).ex fun ρ => μ (f ↾ ρ) + Y ρ + W / η * (if ¬Intact ms ρ then 1 else 0) +
        η / W * ((L (path ms (fun _ => false) ↾ ρ) : ℝ) ^ 2 + (L (path ms (fun _ => true) ↾ ρ) : ℝ) ^ 2) := by
        refine Law.ex_mono _ fun ρ => ?_
        by_cases h : Intact ms ρ
        · exact le_add_of_le_of_nonneg (by simpa [h] using intact ρ h) (by positivity)
        · have whole : μ (path ms f ↾ ρ) ≤ μ (f ↾ ρ) + (μ (path ms (fun _ => false) ↾ ρ) + μ (path ms (fun _ => true) ↾ ρ)) := by
            simp only [path, decisionList_restrict]
            exact hμ.decisionList_le _ _
          have part (b) := (hL (path ms (fun _ => b) ↾ ρ)).trans (am_gm _)
          rw [ite_eq_left h]
          linarith [part false, part true, div_pos W0 hη, hY ρ]
    _ ≤ ((ℛ ι p).ex fun ρ => μ (f ↾ ρ)) + (ℛ ι p).ex Y + W / η * (∑ₗ m ∈ ms, failure p m.formula.eval) +
        η / W * (7 * C₀ * W ^ 2 + 7 * C₀ * W ^ 2) := by
        simp only [Law.ex_add, Law.ex_const_mul, ← Law.pr_eq]
        gcongr
        exacts [pr_not_intact_le ms, ex_L_segment_sq_le h0 h1 hW size _, ex_L_segment_sq_le h0 h1 hW size _]
    _ = _ := by field_simp; ring

/-- **Lemma 13.6.** Suppose that an intact segment adds at most `Y` to a measure, and that the mean of `Y` is at most p²
times the weights `w` of its members, plus 3ηW. Then the same weights bound the measure of the restricted formula, up to
a small fraction of p² L and the price of the slack in the band. -/
theorem Parameters.ex_measure_le (P : Parameters) (hμ : IsMeasure μ) (hL : ∀ f, μ f ≤ L f) (h0 : 0 < p) (hp : p ≤ P.γ)
    (Y : List (Member ι) → Restriction ι → ℝ) (w : DeMorganFormula ι → ℝ) (nonneg : ∀ ms ρ, 0 ≤ Y ms ρ)
    (intact : ∀ ms f ρ, Intact ms ρ → μ (decisionList (fun m => Member.test m ↾ ρ) Member.label ms f) ≤ μ f + Y ms ρ)
    (mean : ∀ ms, (ℛ ι p).ex (Y ms) ≤ ∑ₗ m ∈ ms, p ^ 2 * w m.formula + 3 * (P.η * P.W))
    {F : DeMorganFormula ι} (large : P.l₂ p < F.size) :
    ((ℛ ι p).ex fun ρ => μ (F.eval ↾ ρ)) ≤
      p ^ 2 * (sumMaximal (P.l₂ p) w F + 162 * C₀ * P.η * F.size + P.price * P.bandSlack p F) := by
  have hC := one_le_C₀; have hη := P.η_pos; have hW := P.W_pos; have hγ := P.γ_pos
  have h1 := hp.trans P.γ_le_one
  have risk (H : DeMorganFormula ι) : P.W / P.η * failure p H.eval ≤
      p ^ 2 * (26 * C₀ * P.η * H.size + P.price * (mass (P.l₀ p) H - Φ H.eval)) := by
    refine (mul_le_mul_of_nonneg_left (failure_le h0 hp P.γ_small H) (by positivity)).trans_eq ?_
    rw [show P.W / P.η = P.η / P.γ by rw [P.γ_eq]; field_simp, price, l₀]
    field_simp
  have total := le_of_segments (G := fun f => (ℛ ι p).ex fun ρ => μ (f ↾ ρ)) (B := 17 * C₀ * P.η * P.W)
    (w := fun H => p ^ 2 * w H + p ^ 2 * (26 * C₀ * P.η * H.size + P.price * (mass (P.l₀ p) H - Φ H.eval)))
    (l := P.l₂ p) ((one_le_div (by positivity)).2 ((pow_le_one₀ h0.le h1).trans P.one_le_W)) ?zero ?branch ?segment large
  case zero => exact Law.ex_le_const _ fun _ => (hμ.const false).le
  case branch =>
    exact fun c f g => le_add_of_le_of_nonneg ((Law.ex_mono _ fun ρ => hμ.gate_le c (f ↾ ρ) (g ↾ ρ)).trans_eq (Law.ex_add ..))
      (by positivity)
  case segment =>
    intro ms f _ size
    have segment := ex_segment_le hμ hL h0 h1 hη P.one_le_W size f (nonneg ms) fun ρ h => by
      rw [path, decisionList_restrict]; exact intact ms _ ρ h
    have defects := List.sum_le_sum (l := ms) fun m _ => risk m.formula
    rw [List.sum_map_mul_left] at defects
    rw [List.sum_map_add]
    linarith [mean ms, le_mul_of_one_le_left (mul_pos hη hW).le hC]
  simp only [mass, sumMaximal_add, sumMaximal_sub, sumMaximal_const_mul, sumMaximal_size, sumMaximal_sumMaximal F P.l₀_le_l₂,
    show 17 * C₀ * P.η * P.W / P.l₂ p = 17 * C₀ * P.η * p ^ 2 by rw [l₂]; field_simp] at total
  simp only [bandSlack, mass]
  linarith

end Majority
