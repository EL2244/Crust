import CliqueToHypergraph.Circuits.Random

/-!
# Reweighting independent signs (for Lemma 5.4)

Signs that were drawn with the means `m` can stand in for signs with nearby means `m'`, if we weight them by the
likelihood ratio. The ratio is cut off at some `K` and divided by it, so that the weight is a number in `[0, 1]`.
-/

noncomputable section

namespace CliqueToHypergraph

open Complexity Finset

variable {ι : Type} [Fintype ι] {m m' : ι → ℝ}

/-- The probability of `y` under the means `m'`, divided by its probability under the means `m`. -/
def likelihoodRatio (m m' : ι → ℝ) (y : ι → Bool) : ℝ := ∏ i, (1 + m' i * sgn (y i)) / (1 + m i * sgn (y i))

/-- The likelihood ratio, cut off at `K` and divided by `K`. -/
def acceptance (K : ℕ) (m m' : ι → ℝ) (y : ι → Bool) : ℝ := min 1 (likelihoodRatio m m' y / K)

theorem half_le_one_add_mul_sgn {a : ℝ} (ha : |a| ≤ 1 / 2) (b : Bool) : 1 / 2 ≤ 1 + a * sgn b := by
  obtain ⟨_, _⟩ := abs_le.1 ha
  cases b <;> simp only [sgn_true, sgn_false] <;> linarith

theorem one_add_mul_sgn_pos {a : ℝ} (ha : |a| ≤ 1 / 2) (b : Bool) : 0 < 1 + a * sgn b :=
  one_half_pos.trans_le (half_le_one_add_mul_sgn ha b)

theorem ex_likelihoodRatio_mul (hm : ∀ i, |m i| ≤ 1 / 2) (hm' : ∀ i, |m' i| ≤ 1 / 2) (f : (ι → Bool) → ℝ) :
    ((signs m).ex fun y => likelihoodRatio m m' y * f y) = (signs m').ex f := by
  classical
  simp only [Law.ex_eq_sum_mass]
  refine sum_congr rfl fun y _ => ?_
  rw [mass_signs_eq_prod fun i => (hm i).trans (by norm_num), mass_signs_eq_prod fun i => (hm' i).trans (by norm_num),
    likelihoodRatio, ← mul_assoc, ← prod_mul_distrib]
  refine congrArg (· * f y) (prod_congr rfl fun i _ => ?_)
  have := (one_add_mul_sgn_pos (hm i) (y i)).ne'
  field_simp

theorem ex_likelihoodRatio_sq_le (hm : ∀ i, |m i| ≤ 1 / 2) :
    ((signs m).ex fun y => likelihoodRatio m m' y ^ 2) ≤ ∏ i, (1 + 2 * (m' i - m i) ^ 2) := by
  simp only [likelihoodRatio, ← prod_pow]
  refine (Law.ex_pi_prod _ fun i b => ((1 + m' i * sgn b) / (1 + m i * sgn b)) ^ 2).trans_le <|
    prod_le_prod₀ (fun i _ => Law.ex_nonneg _ _ fun _ => sq_nonneg _) fun i _ => ?_
  obtain ⟨low, high⟩ := abs_le.1 (hm i)
  have : 1 + m i ≠ 0 := by linarith
  have : 1 - m i ≠ 0 := by linarith
  have variance : 1 / 2 ≤ (1 + m i) * (1 - m i) := by nlinarith only [low, high]
  calc _ = 1 + (m' i - m i) ^ 2 / ((1 + m i) * (1 - m i)) := by
        rw [ex_randomSign, clip_of_abs_le ((hm i).trans (by norm_num))]
        simp only [sgn_true, sgn_false, mul_one, mul_neg, ← sub_eq_add_neg]
        field_simp
        ring
    _ ≤ 1 + (m' i - m i) ^ 2 / (1 / 2) :=
        add_le_add le_rfl (div_le_div_of_nonneg_left (sq_nonneg _) one_half_pos variance)
    _ = _ := by ring

/-- Cutting off the likelihood ratio at `K` costs at most its second moment over `4 K`. -/
theorem abs_ex_acceptance_sub_le {K : ℕ} (hK : 0 < K) (hm : ∀ i, |m i| ≤ 1 / 2) (hm' : ∀ i, |m' i| ≤ 1 / 2)
    {f : (ι → Bool) → ℝ} (hf : ∀ y, |f y| ≤ 1) {L : ℝ} (near : ∏ i, (1 + 2 * (m' i - m i) ^ 2) ≤ L) :
    |K * ((signs m).ex fun y => acceptance K m m' y * f y) - (signs m').ex f| ≤ L / (4 * K) := by
  have hK : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have cut (ρ : ℝ) : |K * min 1 (ρ / K) - ρ| ≤ ρ ^ 2 / (4 * K) := by
    rcases le_total ρ K with h | h
    · rw [min_eq_right ((div_le_one hK).2 h), mul_div_cancel₀ _ hK.ne', sub_self, abs_zero]
      positivity
    · rw [min_eq_left ((one_le_div hK).2 h), abs_of_nonpos (by linarith), le_div_iff₀ (by positivity)]
      linarith [sq_nonneg (ρ - 2 * K)]
  rw [← ex_likelihoodRatio_mul hm hm', ← Law.ex_const_mul]
  refine (Law.abs_ex_sub_le _ (e := fun y => likelihoodRatio m m' y ^ 2 / (4 * K)) fun y => ?_).trans ?_
  · rw [← mul_assoc, ← sub_mul, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hf y)).trans (cut _)
  · rw [Law.ex_div_const]
    exact div_le_div_of_nonneg_right ((ex_likelihoodRatio_sq_le hm).trans near) (by positivity)

theorem abs_cutoff_le (K : ℕ) {ρ : ℝ} (h : 0 ≤ ρ) : |min 1 (ρ / K)| ≤ 1 := by
  rw [abs_of_nonneg (le_min zero_le_one (div_nonneg h K.cast_nonneg))]
  exact min_le_left _ _

/-- A small circuit tosses a sign whose mean is such a weight, since the logarithm of a product is a linear form. -/
theorem tossable_cutoff (K : ℕ) {factor : ι → Bool → ℝ} (pos : ∀ i b, 0 < factor i b) :
    Tossable (17 * (Fintype.card ι * 12 + 3) ^ 4 + 1) fun x : ι → Bool => min 1 ((∏ i, factor i (x i)) / K) := by
  refine ⟨fun x => abs_cutoff_le K (prod_nonneg fun i _ => (pos i _).le), ?_⟩
  have input (i : ι) : Easy 0 fun x : ι → Bool => x i = true := .bit (IsProj.apply i).localCirc
  have linear := EasyReal.sum univ fun i =>
    EasyReal.ite (input i) (.const (Real.log (factor i true))) (.const (Real.log (factor i false)))
  have mono : Monotone fun t => (1 + min 1 (Real.exp t / K)) / 2 := fun a b h => by
    have := min_le_min (le_refl 1) (div_le_div_of_nonneg_right (Real.exp_le_exp.2 h) (K.cast_nonneg (α := ℝ)))
    dsimp only
    linarith
  refine (RandomCirc.coin_monotone mono linear).congr fun x => ?_
  have exp_log (i : ι) : factor i (x i) = Real.exp (if x i then (factor i true).log else (factor i false).log) := by
    cases x i <;> simp [Real.exp_log (pos i _)]
  rw [randomSign, Real.exp_sum, prod_congr rfl fun i _ => exp_log i]

end CliqueToHypergraph
