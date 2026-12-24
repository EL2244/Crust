import SumOfPermutations.Divergence.Race
import SumOfPermutations.Divergence.Forward

/-!
# Inverse queries (Proposition 12.4)

The real law `p` of the answer is close to `r = w̃ λ`, by Lemma 12.3. The time adds two terms to the divergence. Each is
about the sum of the variances of the rates, and they cancel.
-/

noncomputable section
namespace SumOfPermutations.Timed
open Finset
open Real (exp log)
variable {Γ : Graph} {P : Params Γ} {s : Timed Γ} {y : Γ.V}

/-- The relative error of `w̃_x(z)` against `w_x(z)`. -/
def bias (s : Timed Γ) (x : Γ.X) (z : Γ.Z) : ℝ := ((s.beliefAt x).mass z - s.view.colorProb x z) / s.view.colorProb x z

theorem sum_inverseModel (s : Timed Γ) (y : Γ.V) (f : Γ.X → Γ.Z → ℝ) :
    ∑ e ∈ s.view.candidates (.inverse y), s.inverseModel y e * f e.input e.color =
      ∑ x ∈ s.view.table.inputsᶜ, (s.beliefAt x).ex fun z => s.view.rate (.inr (.inverse y)) z * f x z := by
  simp only [View.sum_candidates_inverse, Law.ex_eq_sum_mass, inverseModel]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

namespace Early
variable (hs : s.Early P) (good : s.Good P)
include hs good

theorem bias_spec (x : Γ.X) (z : Γ.Z) :
    (s.beliefAt x).mass z = s.view.colorProb x z * (1 + s.bias x z) ∧ -0.03 ≤ s.bias x z := by
  obtain ⟨lower, upper⟩ := hs.belief_bounds good x z
  rw [bias]
  rcases le_or_gt (s.view.colorProb x z) 0 with zero | pos
  · rw [show s.view.colorProb x z = 0 by linarith, div_zero]
    constructor <;> linarith
  · exact ⟨by field_simp; ring, (le_div_iff₀ pos).2 (by linarith)⟩

theorem comparable_inverseModel (hy : y ∉ s.view.table.used) {e : Entry Γ} (he : e ∈ s.view.candidates (.inverse y)) :
    Comparable (s.view.entryProb e) (s.inverseModel y e) := by
  obtain ⟨x, v, z⟩ := e
  obtain ⟨answers, hx⟩ := View.mem_candidates.1 he
  have ends : v ∈ s.view.table.used ∨ Γ.mate v z ∈ s.view.table.used ↔ Γ.mate y z ∈ s.view.table.used := by
    obtain rfl | rfl : y = v ∨ y = Γ.mate v z := Graph.mem_edge.1 answers <;> simp [hy]
  by_cases used : Γ.mate y z ∈ s.view.table.used
  · exact .inl ⟨hs.view.entryProb_of_used good.1 hx (ends.2 used), by
      simp [inverseModel, View.rate, hs.view.weights.α_used _ used]⟩
  obtain ⟨hv, hv'⟩ := not_or.1 (mt ends.1 used)
  obtain ⟨mass, small⟩ := hs.bias_spec good x z
  rw [show s.inverseModel y ⟨x, v, z⟩ = s.view.colorProb x z / (2 * Γ.L) *
    (s.view.β y * s.view.table.α (Γ.mate y z) * s.view.table.h z * (1 + s.bias x z)) by
      simp only [inverseModel, View.rate, mass]; ring]
  refine hs.view.comparable_entryProb good.1 hx hv hv' (le_trans (b := 0.992 * 0.96 * 0.98 * (1 + -0.03)) (by norm_num) ?_)
  have β := (hs.view.unused_ge hy).2
  have α := (hs.view.unused_ge used).1
  have h := (hs.view.color_bounds z).1
  gcongr

/-- The error of `r` has three sources: the weights, the product form, and the distribution of an unseen color. -/
theorem inverseModel_near {x : Γ.X} {v : Γ.V} {z : Γ.Z} (hx : x ∉ s.view.table.inputs) (answers : y ∈ Γ.edge v z) :
    |s.inverseModel y ⟨x, v, z⟩ - s.view.entryProb ⟨x, v, z⟩| ≤
      s.view.colorProb x z / (2 * Γ.L) * (|s.view.Δ y z| + 1.05 * P.δ + 1.07 * |s.bias x z|) := by
  have nonneg : 0 ≤ s.view.colorProb x z := Law.pr_nonneg _ _
  have unseen : |s.view.colorProb x z / 2 * s.view.rate (.inr (.inverse y)) z * s.bias x z| ≤
      s.view.colorProb x z / 2 * (1.07 / Γ.L) * |s.bias x z| := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg (by positivity) (hs.view.rate_nonneg _ z))]
    gcongr
    exact hs.view.rate_le _ z
  refine le_trans (le_of_eq (congrArg _ ?_))
    (((abs_add_le _ _).trans (add_le_add (hs.view.rate_near_entryProb good.1 hx answers) unseen)).trans_eq (by ring))
  simp only [inverseModel, (hs.bias_spec good x z).1]
  ring

/-- The mean square of that error. Up to `μ` inputs can share a color with a large `Δ`. -/
theorem sum_error_sq_le (y : Γ.V) :
    ∑ x, ∑ z, s.view.colorProb x z / Γ.L * (|s.view.Δ y z| + 1.05 * P.δ + 1.07 * |s.bias x z|) ^ 2 ≤
      (1.6 * (√P.μ * s.view.ε) + 1.05 * P.δ + 1.07 * s.κ) ^ 2 := by
  have L := Γ.L_pos
  have δ := P.δ_pos
  have ε : 0 ≤ s.view.ε := rms_nonneg _ _
  have κ : 0 ≤ s.κ := Real.sqrt_nonneg _
  have nonneg (p : Γ.X × Γ.Z) : 0 ≤ s.view.colorProb p.1 p.2 / Γ.L := div_nonneg (Law.pr_nonneg _ _) L.le
  have average {f : Γ.X × Γ.Z → ℝ} {b : ℝ} (h : ∀ x, ∑ z, s.view.colorProb x z * f (x, z) ≤ b) :
      ∑ p : Γ.X × Γ.Z, s.view.colorProb p.1 p.2 / Γ.L * f p ≤ b := by
    simpa only [Fintype.sum_prod_type, div_mul_eq_mul_div, ← sum_div, Fintype.expect_eq_sum_div_card, Graph.L] using
      expect_le univ_nonempty fun x _ => h x
  rw [← Fintype.sum_prod_type']
  refine weighted_add_le nonneg (by positivity) (by positivity)
    (weighted_add_le nonneg (by positivity) (by positivity) ?weights (average fun x => ?product)) (average fun x => ?unseen)
  case weights =>
    have shared (z : Γ.Z) : ∑ x, s.view.colorProb x z ≤ P.μ := by
      have : (s.view.count z : ℝ) + 1 ≤ P.μ := by exact_mod_cast good.1 z
      linarith [hs.view.sum_colorProb z, hs.view.card_fresh_mul_w_le z]
    simp only [Fintype.sum_prod_type_right, div_mul_eq_mul_div, ← sum_div, ← sum_mul, sq_abs]
    rw [div_le_iff₀ L, mul_pow, mul_pow, Real.sq_sqrt P.μ.cast_nonneg]
    refine (sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (shared z) (sq_nonneg _)).trans ?_
    rw [← mul_sum]
    linarith [mul_le_mul_of_nonneg_left (hs.view.sum_Δ_sq_le y) (P.μ.cast_nonneg (α := ℝ))]
  case product =>
    have total : ∑ z, s.view.colorProb x z = 1 := (s.view.posterior.map (·.color x)).sum_mass
    rw [← sum_mul, total, one_mul]
  case unseen =>
    rw [mul_pow]
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (hs.chi_belief_le x) (sq_nonneg _))
    rw [mul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [mul_pow, sq_abs, bias]
    by_cases zero : s.view.colorProb x z = 0
    · simp [zero]
    · field_simp

/-- (12.4) -/
theorem chi_inverseModel_le (y : Γ.V) :
    ∑ e ∈ s.view.candidates (.inverse y), (s.inverseModel y e - s.view.entryProb e) ^ 2 / s.view.entryProb e ≤
      (1.7 * √P.μ * s.view.ε + 1.1 * s.κ + 1.1 * P.δ) ^ 2 := by
  calc _ ≤ (∑ x, ∑ z, s.view.colorProb x z / Γ.L * (|s.view.Δ y z| + 1.05 * P.δ + 1.07 * |s.bias x z|) ^ 2) / 0.95 := by
        simp only [View.sum_candidates_inverse, sum_div]
        refine le_trans (sum_le_sum fun x hx => sum_le_sum fun z _ => ?_) (sum_le_sum_of_subset_of_nonneg (subset_univ _)
          fun x _ _ => sum_nonneg fun z _ =>
            div_nonneg (mul_nonneg (div_nonneg (Law.pr_nonneg _ _) Γ.L_pos.le) (sq_nonneg _)) (by norm_num))
        have term (v : Γ.V) (answers : y ∈ Γ.edge v z) :=
          hs.view.chi_entryProb_le good.1 (mem_compl.1 hx) v z (hs.inverseModel_near good (mem_compl.1 hx) answers)
        exact (add_le_add (term y (by simp)) (term (Γ.mate y z) (by simp))).trans_eq (by ring)
    _ ≤ _ := by
        have ε : 0 ≤ √P.μ * s.view.ε := mul_nonneg (Real.sqrt_nonneg _) (rms_nonneg _ _)
        have κ : 0 ≤ s.κ := Real.sqrt_nonneg _
        have δ := P.δ_pos
        have round := pow_le_pow_left₀ (a := 1.6 * (√P.μ * s.view.ε) + 1.05 * P.δ + 1.07 * s.κ)
          (b := 0.974 * (1.7 * √P.μ * s.view.ε + 1.1 * s.κ + 1.1 * P.δ)) (by linarith) (by linarith) 2
        rw [mul_pow] at round
        exact (div_le_iff₀' (by norm_num)).2
          ((hs.sum_error_sq_le good y).trans (round.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))))

/-- (12.5): the mean logarithm of the ratio of the real and the ideal density. -/
theorem sum_log_ratio_le (hy : y ∉ s.view.table.used) :
    ∑ e ∈ s.view.candidates (.inverse y),
        s.view.entryProb e * (log (s.view.entryProb e / s.inverseModel y e) - Γ.clock.ex (s.timeFactor y e)) ≤
      0.6 * (1.7 * √P.μ * s.view.ε + 1.1 * s.κ + 1.2 * P.δ) ^ 2 := by
  have L := Γ.L_pos
  have chi := hs.chi_inverseModel_le good y
  have large : 1.1 * P.δ ≤ 1.7 * √P.μ * s.view.ε + 1.1 * s.κ + 1.1 * P.δ := by
    linarith [mul_nonneg (Real.sqrt_nonneg P.μ) (show 0 ≤ s.view.ε from rms_nonneg _ _), show 0 ≤ s.κ from Real.sqrt_nonneg _]
  rw [show 1.7 * √P.μ * s.view.ε + 1.1 * s.κ + 1.2 * P.δ = 1.7 * √P.μ * s.view.ε + 1.1 * s.κ + 1.1 * P.δ + 0.1 * P.δ by ring]
  generalize 1.7 * √P.μ * s.view.ε + 1.1 * s.κ + 1.1 * P.δ = χ at *
  have χ_nonneg : 0 ≤ χ := by linarith [P.δ_pos]
  have comparable := fun e => hs.comparable_inverseModel good hy (e := e)
  have nonneg (e : Entry Γ) : 0 ≤ s.view.entryProb e := Law.pr_nonneg _ _
  have total := hs.view.sum_candidates (a := .inverse y) (mt Table.mem_used.2 hy)
  -- The input and its color.
  have first := divergence_le_chi comparable
  have means := s.sum_inverseModel y fun _ _ => 1
  simp only [mul_one] at means
  -- The winner tends to be fast. Under `r` its excess rate is exactly the sum of the variances.
  have second := sum_sub_mul_le_chi nonneg comparable total χ_nonneg chi (by positivity) fun e =>
    hs.view.abs_rate_sub_ex_le (.inr (.inverse y)) (s.beliefAt e.input) e.color
  have excess (ν : Law Γ.Z) (f : Γ.Z → ℝ) : (ν.ex fun z => f z * (f z - ν.ex f)) = ν.variance f := by
    simp only [mul_sub, Law.ex_sub, Law.ex_mul_const, Law.variance_eq, sq]
  have variances := s.sum_inverseModel y fun x z =>
    s.view.rate (.inr (.inverse y)) z - (s.beliefAt x).ex (s.view.rate (.inr (.inverse y)))
  simp only [excess] at variances
  -- The losers give that sum back.
  have third := sum_le_sum fun e (he : e ∈ s.view.candidates (.inverse y)) =>
    mul_le_mul_of_nonneg_left (hs.le_ex_timeFactor y (View.mem_candidates.1 he).2) (nonneg e)
  have expand (p a b c : ℝ) : p * (1 - a + b - c) = p * (1 + b - c) - p * a := by ring
  simp only [expand, sum_sub_distrib, ← sum_mul, total] at third
  have round : 0.6 * χ ^ 2 + χ * (1.07 / Γ.L) + 62 / Γ.L ^ 2 ≤ 0.6 * (χ + 0.1 * P.δ) ^ 2 := by
    have δ := P.δ_ge
    simp only [div_eq_mul_inv, ← inv_pow] at δ ⊢
    have pos := inv_pos.2 L
    linarith [mul_le_mul_of_nonneg_left δ χ_nonneg, mul_le_mul_of_nonneg_left δ pos.le, mul_le_mul_of_nonneg_left large pos.le,
      sq_nonneg P.δ, sq_nonneg Γ.L⁻¹]
  simp only [mul_sub (s.view.entryProb _) (log _), sum_sub_distrib]
  linarith

/-- Proposition 12.4 for an inverse query. -/
theorem inverse_divergence (hy : y ∉ s.view.table.used) :
    s.DivergesAtMost (.inr (.inverse y)) (0.6 * (1.7 * √P.μ * s.view.ε + 1.1 * s.κ + 1.2 * P.δ) ^ 2) := by
  have new : ¬∃ old ∈ s.view.table, old.Answers (.inverse y) := mt Table.mem_used.2 hy
  refine (DivergesAtMost.of_density (c := .inr (.inverse y)) hs.view.toValid (·.answer (.inverse y)) .inr (fun _ => rfl)
    (s.view.raceDensity y) (fun e τ => log (s.view.entryProb e / s.inverseModel y e) - s.timeFactor y e τ)
    (hs.view.raceDensity_nonneg y)
    (fun F u pos => sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (hs.view.ex_raceDensity_le hy F e) (pos _).le)
    fun π fits τ u => ?_).mono (le_of_eq_of_le ?_ (hs.sum_log_ratio_le good hy))
  · have candidate := fits.answer_mem_candidates new
    have real := hs.view.entryProb_answer_pos fits (.inverse y)
    have model := (hs.comparable_inverseModel good hy candidate).pos real
    rw [ex_raceDensity fits hy, View.pr_answer_eq (View.mem_candidates.1 candidate).1, neg_sub, Real.exp_sub,
      Real.exp_log (div_pos real model)]
    field_simp
  · simp only [← hs.view.ex_answer new, Γ.clock.ex_sub, Law.ex_const]

end Early
end SumOfPermutations.Timed
