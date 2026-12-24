import Majority.SensitivityMoment.Tilt
import Majority.SensitivityMoment.TwoVariables
import Majority.Background.RareVariables
import Shared.Complexity.Boolean.Network
import Shared.LinearAlgebra.Logb
import Shared.Probability.Concentration.Jensen

/-!
# Monotone formulas for majority need n^(5/2) / 1500 leaves (Section 6)

Score a function by a weighted mean of a power of its sensitivity. A variable scores 1, and for exponents between 2.5
and 2.51 a monotone gate scores no more than its two inputs (`SensitivityMoment/Subadditivity.lean`). So a monotone
formula scores at most its size. At the exponent 5/2, the weights may be tilted towards close votes, and then majority
scores a constant times n^(5/2) (`SensitivityMoment/Tilt.lean`).

This is the paper's proof, with a tangent plane in place of Hölder's inequality in (6.4). We derive the bound for all
thresholds first, and majority on any number of variables is a case of it.
-/

namespace Majority
open Complexity Finset Real Moment

/-! ## A monotone formula scores at most its size -/

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {δ θ : ℝ} {f : BoolFn ι}

/-- **Corollary 6.3.** -/
theorem weightedScore_le_Lmon (h : Admissible δ θ) {w : (ι → Bool) → ℝ} (hw : SlowlyVarying θ w) (hf : Monotone f) :
    weightedScore (2 + δ) w f ≤ Lmon f * ∑ x, w x := by
  obtain ⟨F, mono, rfl, size⟩ := exists_smallest_monotoneFormula hf
  rw [← size]
  clear size hf
  induction F with
  | const b =>
    have : 2 + δ ≠ 0 := by linarith [h.half_le]
    simp [weightedScore, sensitivity, DeMorganFormula.eval, DeMorganFormula.size, this]
  | lit i b =>
    have one (x) : sensitivity (DeMorganFormula.lit i b).eval x = 1 :=
      card_eq_one.2 ⟨i, Finset.ext fun j => by by_cases e : i = j <;> cases b <;> simp [DeMorganFormula.eval, e, Ne.symm]⟩
    simp [weightedScore, one, DeMorganFormula.size]
  | and F G hF hG =>
    rw [DeMorganFormula.size, Nat.cast_add, add_mul]
    exact (weightedScore_and_le h hw (monotone_of_isMonotone mono.1) (monotone_of_isMonotone mono.2)).trans
      (add_le_add (hF mono.1) (hG mono.2))
  | or F G hF hG =>
    rw [DeMorganFormula.size, Nat.cast_add, add_mul]
    exact (weightedScore_or_le h hw (monotone_of_isMonotone mono.1) (monotone_of_isMonotone mono.2)).trans
      (add_le_add (hF mono.1) (hG mono.2))

private theorem score_eq (q : ℝ) (f : BoolFn ι) : score q f = weightedScore q (fun _ => 1) f / Fintype.card (ι → Bool) := by
  simp only [score, ex_unif, weightedScore, one_mul]

omit [Fintype ι] in
private theorem slowlyVarying_one (h : Admissible δ θ) : SlowlyVarying θ fun _ : ι → Bool => 1 :=
  ⟨fun _ => zero_le_one, fun _ _ => (mul_one θ).trans_le h.θ_le_one⟩

/-- **Corollary 6.3,** with equal weights. -/
theorem score_le_Lmon (h : Admissible δ θ) (hf : Monotone f) : score (2 + δ) f ≤ Lmon f := by
  rw [score_eq, div_le_iff₀ (Nat.cast_pos.2 Fintype.card_pos)]
  simpa using weightedScore_le_Lmon h (slowlyVarying_one h) hf

end

theorem score_is_subadditive : ScoreIsSubadditive := by
  intro n f g hf hg
  have h := admissible_half
  simp only [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, score_eq, ← add_div]
  exact ⟨div_le_div_of_nonneg_right (weightedScore_and_le h (slowlyVarying_one h) hf hg) (Nat.cast_nonneg _),
    div_le_div_of_nonneg_right (weightedScore_or_le h (slowlyVarying_one h) hf hg) (Nat.cast_nonneg _)⟩

/-- **Theorem 2.1.** The second inequality follows from the first by Jensen's inequality. -/
theorem sensitivity_bound : SensitivityBound := by
  intro n f hf
  have h : score (5 / 2) f ≤ Lmon f := (by norm_num : 2 + 1 / 2 = (5 / 2 : ℝ)) ▸ score_le_Lmon admissible_half hf
  refine ⟨h, ?_⟩
  rw [← inv_div, le_rpow_inv_iff_of_pos (totalInfluence_nonneg f) (Nat.cast_nonneg _) (by norm_num)]
  exact (Law.jensen_rpow _ (fun _ _ => Nat.cast_nonneg _) (by norm_num)).trans h

/-! ## Majority and other thresholds -/

/-- **Inequality (6.5).** For an odd number of voters, we compare the two estimates of the tilted score. -/
theorem le_Lmon_majority_odd (m : ℕ) : (2 * (m + 1) : ℝ) ^ (5 / 2 : ℝ) / 1500 ≤ Lmon (majority (2 * m + 1)) := by
  have h := admissible_half
  have lower := le_weightedScore_majority h.θ_pos (by norm_num) (q := 2 + 1 / 2) (by norm_num) m
  have upper := weightedScore_le_Lmon h (slowlyVarying_tilt h.θ_pos.le h.θ_le_one m) (monotone_majority _)
  refine le_trans ?_ (le_of_mul_le_mul_right (lower.trans upper) (sum_pos (fun _ _ => pow_pos h.θ_pos _) univ_nonempty))
  have : (2 : ℝ) ^ (5 / 2 : ℝ) ≤ (1 - 0.9961) * 1500 := by numerical
  rw [mul_rpow zero_le_two (by positivity), mul_div_right_comm, show 2 + 1 / 2 = (5 / 2 : ℝ) by norm_num]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (by norm_num)).2 this) (by positivity)

/-- A threshold r layers from the nearer end becomes a majority when we keep only 2r - 1 variables, and we can choose
these to have at most their share of the leaves. -/
theorem le_Lmon_threshold {n k : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) :
    n * (2 * (min k (n - k + 1) : ℕ) : ℝ) ^ (3 / 2 : ℝ) / 1500 ≤ Lmon (threshold n k) := by
  obtain ⟨m, hm⟩ : ∃ m, min k (n - k + 1) = m + 1 := ⟨min k (n - k + 1) - 1, by omega⟩
  have rare : n * Lmon (majority (2 * m + 1)) ≤ 2 * (m + 1) * Lmon (threshold n k) := by
    obtain ⟨F, mono, eval, size⟩ := exists_smallest_monotoneFormula (monotone_threshold n k)
    obtain ⟨G, pad, ones_pad, evalG, monoG, sizeG⟩ :=
      exists_rare_variables F (decide (k ≠ m + 1)) (r := 2 * m + 1) (by rw [Fintype.card_fin]; omega)
    have computes : G.eval = majority (2 * m + 1) := funext fun y => by
      simp only [evalG, eval, threshold, majority, ones_pad, Fintype.card_fin, decide_eq_decide, decide_eq_true_eq]
      split_ifs <;> omega
    rw [Fintype.card_fin, size] at sizeG
    exact (Nat.mul_le_mul_left n (computes ▸ Lmon_le_size (monoG mono))).trans (sizeG.trans (Nat.mul_le_mul_right _ (by omega)))
  rw [hm, Nat.cast_succ]
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 * (m + 1))
  calc _ = n * ((2 * (m + 1) : ℝ) ^ (5 / 2 : ℝ) / 1500) := by
        rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, rpow_add_one (by positivity)]; ring
    _ ≤ n * Lmon (majority (2 * m + 1)) := mul_le_mul_of_nonneg_left (le_Lmon_majority_odd m) n.cast_nonneg
    _ ≤ _ := by exact_mod_cast rare

/-- **Theorem 1.1.** -/
theorem monotone_formula_bound : MonotoneFormulaBound := by
  intro n
  obtain rfl | hn := n.eq_zero_or_pos
  · simp
  rw [majority_eq_threshold, show (5 / 2 : ℝ) = 1 + 3 / 2 by norm_num, rpow_one_add' n.cast_nonneg (by norm_num)]
  refine le_trans ?_ (le_Lmon_threshold (by omega) (by omega))
  gcongr
  norm_cast
  omega

/-- **Corollary 6.4(b).** -/
theorem monotone_threshold_bound : MonotoneThresholdBound := by
  intro n k hk hn r
  have two : 1500 / 531 ≤ (2 : ℝ) ^ (3 / 2 : ℝ) := by numerical
  calc _ = n * (1500 / 531 * (r : ℝ) ^ (3 / 2 : ℝ)) / 1500 := by ring
    _ ≤ n * (2 * r : ℝ) ^ (3 / 2 : ℝ) / 1500 := by rw [mul_rpow zero_le_two r.cast_nonneg]; gcongr
    _ ≤ _ := le_Lmon_threshold hk hn

/-- A monotone circuit of depth d unfolds to a formula with at most 2^d leaves. -/
private theorem Lmon_le_two_pow {n size depth : ℕ} {f : BoolFn (Fin n)} (h : InSizeDepth .monotone f size depth) :
    Lmon f ≤ 2 ^ depth := by
  let P (d : ℕ) (f : BoolFn (Fin n)) : Prop := Monotone f ∧ Lmon f ≤ 2 ^ d
  have step {d f g} (c : Bool) (hf : P d f) (hg : P d g) : P (d + 1) (gate c f g) :=
    ⟨monotone_gate c hf.1 hg.1, (Lmon_gate_le c hf.1 hg.1).trans (by have := hf.2; have := hg.2; omega)⟩
  refine (h.induction (P := P) (fun _ i => ⟨Function.monotone_eval i, (Lmon_variable i).trans Nat.one_le_two_pow⟩)
    (fun _ _ => ⟨monotone_const, by simp⟩) ?_).2
  rintro d _ u (rfl | rfl) ih
  · refine Eq.subst ((gate_false _ _).trans (funext fun x => ?_)) (step false (ih (0 : Fin 2)) (ih (1 : Fin 2)))
    exact (Bool.eq_iff_iff.2 (decide_eq_true_iff.trans (Fin.forall_fin_two.trans Bool.and_eq_true_iff.symm))).symm
  · refine Eq.subst ((gate_true _ _).trans (funext fun x => ?_)) (step true (ih (0 : Fin 2)) (ih (1 : Fin 2)))
    exact (Bool.eq_iff_iff.2 (decide_eq_true_iff.trans (Fin.exists_fin_two.trans Bool.or_eq_true_iff.symm))).symm

/-- **Corollary 6.4(a).** -/
theorem monotone_depth_bound : MonotoneDepthBound := by
  intro n size depth h
  obtain rfl | hn := n.eq_zero_or_pos
  · exact le_trans (by norm_num) depth.cast_nonneg
  have unfolded : (Lmon (majority n) : ℝ) ≤ 2 ^ depth := by exact_mod_cast Lmon_le_two_pow h
  have : logb 2 ((n : ℝ) ^ (5 / 2 : ℝ)) ≤ logb 2 (2 ^ (depth + 11)) := by
    refine logb_le_logb_of_le one_lt_two (by positivity) ?_
    rw [pow_add]
    linarith [monotone_formula_bound n, pow_pos (zero_lt_two' ℝ) depth]
  rw [logb_rpow_eq_mul_logb_of_pos (by positivity), logb_two_two_pow] at this
  norm_num at this ⊢
  linarith

/-! ## Secret sharing -/

theorem average_share_bound : AverageShareBound := by
  intro n F mono computes
  obtain rfl | hn := n.eq_zero_or_pos
  · simp
  have h := (monotone_formula_bound n).trans (Nat.cast_le.2 (computes ▸ Lmon_le_size mono : Lmon (majority n) ≤ F.size))
  rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, rpow_add_one (by positivity)] at h
  rw [le_div_iff₀ (by positivity)]
  linarith

theorem quoted_size_is_impossible : QuotedSizeIsImpossible := by
  intro C
  have gap : 0 < 3 / 2 - √2 := sub_pos.2 ((sqrt_lt' (by norm_num)).2 (by norm_num))
  filter_upwards [((tendsto_rpow_atTop gap).comp tendsto_natCast_atTop_atTop).eventually_gt_atTop (C * 1500),
    Filter.eventually_gt_atTop 0] with n (large : _ < (n : ℝ) ^ (3 / 2 - √2)) hn
  refine lt_of_lt_of_le ?_ (monotone_formula_bound n)
  rw [show (5 / 2 : ℝ) = 3 / 2 - √2 + (1 + √2) by ring, rpow_add (by positivity) (3 / 2 - √2), mul_div_right_comm]
  exact mul_lt_mul_of_pos_right (by linarith) (by positivity)

end Majority
