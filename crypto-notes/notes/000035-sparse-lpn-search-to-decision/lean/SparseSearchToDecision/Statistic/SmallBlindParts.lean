import SparseSearchToDecision.Estimator
import SparseSearchToDecision.Statistic.Cleaning
import SparseSearchToDecision.Statistic.CrossTerms

/-!
# The blind parts of a clean predictor are small (Lemma 7.6)

The squared norm of a blind part is its correlation with the predictor, minus its correlations with the components of
lower degree. The first is tiny because a blind part is a function of few samples and the predictor is clean. The others
are small by Lemma 7.5.
-/

noncomputable section
namespace SparseSearchToDecision.Statistic
open Complexity Cryptography Finset Function

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n m k t b L : ℕ} [NeZero n] {model : Positions} {P : Predicate k}
  {S : Finset ι} {β : ℝ}

/-! ## The components of lower degree, for one target -/

section OneTarget
variable (a : Tuple n k) (h : (ι → Sample n k) → ℝ)

/-- Lemma 7.5, with the inequality of arithmetic and geometric means, put into equation (7.5). -/
theorem ex_blindPart_sq_le (setting : Setting P n m t L) (small : #S ≤ L) :
    (((model.nullSample P n).iid ι).ex fun z => blindPart model P t a h S z ^ 2) ≤
      (plantedMean model P fun _ z => h z * blindPart model P t a h S z) + (meanWeight model P h S / 16 +
        (∑ I ∈ S.powerset.erase ∅, (16 * L * crossRate P n t L) ^ #I * meanWeight model P h (S \ I)) / 2) := by
  have L_pos : (0 : ℝ) < 16 * L := mul_pos (by norm_num) (Nat.cast_pos.2 setting.L_pos)
  have cross (I : Finset ι) (hI : I ∈ S.powerset.erase ∅) :
      2 * -(plantedMean model P fun x z => component (model.sample P x) h (S \ I) z * blindPart model P t a h S z) ≤
        (16 * L : ℝ)⁻¹ ^ #I * meanWeight model P h S +
          (16 * L * crossRate P n t L) ^ #I * meanWeight model P h (S \ I) := by
    refine two_mul_le_add_of_sq_le_mul (mul_nonneg (pow_nonneg (inv_pos.2 L_pos).le _) (meanWeight_nonneg _))
      (mul_nonneg (pow_nonneg (mul_nonneg L_pos.le (crossRate_nonneg P n t L)) _) (meanWeight_nonneg _)) ?_
    rw [neg_sq, mul_mul_mul_comm, ← mul_pow, inv_mul_cancel_left₀ L_pos.ne']
    exact sq_cross_term_le setting small (mem_powerset.1 (mem_of_mem_erase hI))
  have ratio : #S * (16 * L : ℝ)⁻¹ ≤ 1 / 16 := by
    rw [← div_eq_mul_inv, div_le_iff₀ L_pos]
    linarith [(Nat.cast_le (α := ℝ)).2 small]
  have geometric : ∑ I ∈ S.powerset.erase ∅, (16 * L : ℝ)⁻¹ ^ #I ≤ 1 / 8 :=
    (sum_pow_card_le S (inv_pos.2 L_pos).le (ratio.trans (by norm_num))).trans (by rw [mul_assoc]; linarith)
  have total := sum_le_sum cross
  rw [← mul_sum, sum_neg_distrib, sum_add_distrib, ← sum_mul] at total
  rw [plantedMean_mul_blindPart]
  linarith [mul_le_mul_of_nonneg_right geometric (meanWeight_nonneg (model := model) (P := P) (h := h) S)]

/-- Summed over the sets `S`, the components of lower degree account for at most an eighth of `Φ`. -/
theorem sum_blindPart_sq_le_add (setting : Setting P n m t L) (count : Fintype.card ι ≤ m) (β_nonneg : 0 ≤ β)
    (β_le : β ≤ 1) :
    ∑ S : Finset ι with #S ≤ L, β ^ #S * (((model.nullSample P n).iid ι).ex fun z => blindPart model P t a h S z ^ 2) ≤
      ∑ S : Finset ι with #S ≤ L, β ^ #S * (plantedMean model P fun _ z => h z * blindPart model P t a h S z) +
        ((unif (Str n)).ex fun x => stability (model.sample P x) h β) / 8 := by
  let u : ℝ := 16 * L * crossRate P n t L
  let w : Finset ι → ℝ := meanWeight model P h
  let lower (S : Finset ι) : ℝ := ∑ I ∈ S.powerset.erase ∅, u ^ #I * w (S \ I)
  have u_nonneg : 0 ≤ u := mul_nonneg (by positivity) (crossRate_nonneg P n t L)
  have w_nonneg (S : Finset ι) : 0 ≤ w S := meanWeight_nonneg S
  have lower_nonneg (S : Finset ι) : 0 ≤ lower S :=
    sum_nonneg fun I _ => mul_nonneg (pow_nonneg u_nonneg _) (w_nonneg _)
  have rare : Fintype.card ι * u ≤ 1 / 16 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 count) u_nonneg).trans (by simp only [u]; linarith [setting.rare])
  have error : ∑ S : Finset ι with #S ≤ L, β ^ #S * (w S / 16 + lower S / 2) ≤ (∑ S : Finset ι, β ^ #S * w S) / 8 :=
    calc _ ≤ ∑ S : Finset ι, β ^ #S * (w S / 16 + lower S / 2) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun S _ _ =>
            mul_nonneg (pow_nonneg β_nonneg _) (by linarith [w_nonneg S, lower_nonneg S])
      _ = (∑ S : Finset ι, β ^ #S * w S) / 16 + (∑ S : Finset ι, β ^ #S * lower S) / 2 := by
          simp only [mul_add, sum_add_distrib, sum_div, mul_div_assoc]
      _ ≤ _ := by
          have regrouped : ∑ S : Finset ι, β ^ #S * lower S ≤ 2 * Fintype.card ι * u * ∑ S : Finset ι, β ^ #S * w S :=
            sum_sum_sdiff_le w_nonneg β_nonneg β_le u_nonneg (rare.trans (by norm_num))
          have nonneg : 0 ≤ ∑ S : Finset ι, β ^ #S * w S :=
            sum_nonneg fun S _ => mul_nonneg (pow_nonneg β_nonneg _) (w_nonneg S)
          linarith [mul_le_mul_of_nonneg_right rare nonneg]
  have stability_eq : ((unif (Str n)).ex fun x => stability (model.sample P x) h β) = ∑ S : Finset ι, β ^ #S * w S := by
    simp only [stability, w, meanWeight, Law.ex_sum, Law.ex_const_mul]
  rw [stability_eq]
  refine le_trans ?_ (add_le_add le_rfl error)
  rw [← sum_add_distrib]
  refine sum_le_sum fun S small => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (ex_blindPart_sq_le a h setting (mem_filter.1 small).2) (pow_nonneg β_nonneg _)

end OneTarget

/-! ## The predictor itself -/

variable {H : Tuple n k → (ι → Sample n k) → ℝ}

/-- A clean predictor is almost orthogonal to each of its blind parts. -/
theorem IsClean.mul_blindPart_le (clean : IsClean model P L (1 / resolution n m k b L) H)
    (hH : IsPredictor model P t b L H) (setting : Setting P n m t L) (small : #S ≤ L) :
    ((model.tuple n k).ex fun a => plantedMean model P fun _ z => H a z * blindPart model P t a (H a) S z) ≤
      1 / (8 * (b * m) ^ L) := by
  have norm_le : ((model.tuple n k).ex fun a => plantedMean model P fun _ z => H a z ^ 2) ≤ 1 :=
    (Law.ex_comm _ _ _).trans_le hH.norm_le
  have light : ((model.tuple n k).ex fun a =>
      ((model.nullSample P n).iid ι).ex fun z => |blindPart model P t a (H a) S z|) ≤ 1 := by
    refine (Law.ex_mono _ fun a => ex_abs_blindPart_le).trans ?_
    rw [Law.ex_div_const, Law.ex_add, Law.ex_const]
    linarith
  have B_pos : 0 < ((n : ℝ) ^ (k + 1)) ^ (L + 1) := pow_pos (pow_pos (Nat.cast_pos.2 (NeZero.pos n)) _) _
  calc _ = model.mean P fun _ a z => H a z * blindPart model P t a (H a) S z := Law.ex_comm _ _ _
    _ ≤ ((n : ℝ) ^ (k + 1)) ^ (L + 1) * (1 / resolution n m k b L) :=
        clean.mean_mul_le setting small (fun _ => dependsOn_blindPart) light
    _ = _ := by
        push_cast [resolution]
        rw [← div_div, mul_div_cancel₀ _ B_pos.ne']

/-- **Lemma 7.6.** The blind parts of a clean predictor carry at most a quarter of `Φ`. -/
theorem IsClean.sum_blindPart_sq_le (clean : IsClean model P L (1 / resolution n m k b L) H)
    (hH : IsPredictor model P t b L H) (setting : Setting P n m t L) (count : Fintype.card ι + 1 = m)
    (β_nonneg : 0 ≤ β) (β_le : β ≤ 1) :
    ∑ S : Finset ι with #S ≤ L, β ^ #S * ((model.tuple n k).ex fun a =>
      ((model.nullSample P n).iid ι).ex fun z => blindPart model P t a (H a) S z ^ 2) ≤
        model.meanStability P H β / 4 := by
  have sets : (#{S : Finset ι | #S ≤ L} : ℝ) ≤ m ^ L := mod_cast count ▸ card_small_sets_le (ι := ι) L
  have m_pos : (0 : ℝ) < m ^ L := pow_pos (Nat.cast_pos.2 (by omega)) L
  have tiny : (0 : ℝ) ≤ 1 / (8 * (b * m) ^ L) := by positivity
  have with_predictor : ∑ S : Finset ι with #S ≤ L, β ^ #S * ((model.tuple n k).ex fun a =>
      plantedMean model P fun _ z => H a z * blindPart model P t a (H a) S z) ≤ 1 / (b : ℝ) ^ L / 8 :=
    calc _ ≤ #{S : Finset ι | #S ≤ L} • (1 / (8 * (b * m) ^ L) : ℝ) :=
          sum_le_card_nsmul _ _ _ fun S small =>
            (mul_le_mul_of_nonneg_left (clean.mul_blindPart_le hH setting (mem_filter.1 small).2)
              (pow_nonneg β_nonneg _)).trans (mul_le_of_le_one_left tiny (pow_le_one₀ β_nonneg β_le))
      _ ≤ m ^ L * (1 / (8 * (b * m) ^ L)) := (nsmul_eq_mul _ _).trans_le (mul_le_mul_of_nonneg_right sets tiny)
      _ = _ := by rw [mul_pow, ← mul_assoc 8, ← div_div, mul_div_cancel₀ _ m_pos.ne', div_div, mul_comm]
  have with_lower := (model.tuple n k).ex_mono fun a =>
    sum_blindPart_sq_le_add (model := model) a (H a) setting (by omega) β_nonneg β_le
  have stability_eq : ((model.tuple n k).ex fun a => (unif (Str n)).ex fun x => stability (model.sample P x) (H a) β) =
      model.meanStability P H β := Law.ex_comm _ _ _
  simp only [Law.ex_add, Law.ex_sum, Law.ex_const_mul, Law.ex_div_const, stability_eq] at with_lower
  linarith [hH.le_meanStability β_nonneg]

end SparseSearchToDecision.Statistic
