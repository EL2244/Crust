import CliqueToHypergraph.Forgery.Construction
import CliqueToHypergraph.Forgery.Mirror
import CliqueToHypergraph.Signs.Clipping
import Shared.Probability.Concentration.McDiarmid

/-!
# One weighted row

The inner product of a weighted row with a vector of signs is sub-Gaussian of width 1, and it is scaled by `α` before it
is clipped. So clipping hardly matters, and means and covariances are nearly those of a linear function.
-/

noncomputable section

namespace CliqueToHypergraph.Forgery

open Finset

variable {n : ℕ} {α : ℝ} {Y : Finset (Fin n)} {w w' : Fin n → ℝ}

/-- A vector of signs that is +1 on `Y`, like the row of a vertex of the clique. -/
structure IsRow (Y : Finset (Fin n)) (w : Fin n → ℝ) : Prop where
  sign : ∀ q, |w q| = 1
  clique : ∀ q ∈ Y, w q = 1

/-- Multiplying by such a vector does not change the law of an entry of a random row that is +1 on `Y`. -/
theorem IsRow.ex_sgn_mul (hw : IsRow Y w) (q : Fin n) (φ : ℝ → ℝ) :
    ((randomSign (if q ∈ Y then 1 else 0)).ex fun x => φ (sgn x * w q))
      = (randomSign (if q ∈ Y then 1 else 0)).ex fun x => φ (sgn x) := by
  by_cases hq : q ∈ Y
  · simp only [hw.clique q hq, mul_one]
  rcases (abs_eq zero_le_one).1 (hw.sign q) with h | h <;> simp [hq, h, ex_randomSign, add_comm]

/-! ## One entry -/

/-- A sign of mean `m` times a weight. -/
def weightedSign (n : ℕ) (m : ℝ) : Law ℝ := (randomSign m).bind fun x => (weight n).map fun ω => sgn x * ω

/-- The mean of a weight, which is of order `1 / √n`. -/
def meanWeight (n : ℕ) : ℝ := (weight n).ex fun ω => ω

theorem weightedRow_eq (Y : Finset (Fin n)) :
    weightedRow Y = Law.pi fun q => weightedSign n (if q ∈ Y then 1 else 0) := rfl

theorem weightedSign_one : weightedSign n 1 = weight n := by
  simp only [weightedSign, randomSign_one, Law.pure_bind, sgn_true, one_mul, Law.map_id]

/-- A fair sign times the magnitude of a sum of fair signs is again a sum of fair signs. -/
theorem weightedSign_zero {s : ℝ} (hs : |s| = 1) :
    weightedSign n 0 = law fun e : Fin n → Bool => s * ((∑ j, sgn (e j)) / n) := by
  refine Law.ext' fun φ => ?_
  have symmetric := ex_unif_equiv ((Equiv.refl (Fin n)).arrowCongr Equiv.boolNot)
    fun e => φ (s * ((∑ j, sgn (e j)) / n))
  have both (x : ℝ) : ((unif Bool).ex fun b => φ (sgn b * (|x| / n))) = (φ (s * (x / n)) + φ (s * (-x / n))) / 2 := by
    rcases (abs_eq zero_le_one).1 hs with rfl | rfl <;> rcases abs_choice x with h | h <;>
      simp [ex_unif_bool, h, neg_div, add_comm]
  change ((unif (Fin n → Bool)).ex fun e => φ (s * ((∑ j, sgn (!e j)) / n))) = _ at symmetric
  simp only [sgn_not, sum_neg_distrib] at symmetric
  simp only [weightedSign, weight, randomSign_zero, Law.ex_bind, Law.ex_map, ex_law]
  rw [Law.ex_comm]
  simp only [both, Law.ex_div_const, Law.ex_add, symmetric, add_self_div_two]

theorem ex_weight_sq : ((weight n).ex fun ω => ω ^ 2) = 1 / n := by
  simp only [weight, ex_law, div_pow, sq_abs, Law.ex_div_const, ex_sum_sgn_sq, Fintype.card_fin]
  rw [pow_two, div_self_mul_self', one_div]

theorem meanWeight_nonneg : 0 ≤ meanWeight n :=
  Law.ex_nonneg (unif _) _ fun _ => div_nonneg (abs_nonneg _) n.cast_nonneg

theorem meanWeight_sq_le : meanWeight n ^ 2 ≤ 1 / n := (Law.ex_sq_le _ _).trans_eq ex_weight_sq

theorem meanWeight_bounds (hn : 0 < n) : 1 / 2 ≤ meanWeight n * √n ∧ meanWeight n * √n ≤ 1 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have root := Real.sq_sqrt hn.le
  constructor
  · have khintchine := Law.khintchine_lower (μ := unif Bool) sgn_sq (by simp [ex_unif_bool]) univ fun _ : Fin n => 1
    simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      ← unif_fun] at khintchine
    have half : √n / 2 ≤ √(n / 3) := Real.le_sqrt_of_sq_le (by linarith)
    rw [meanWeight, weight, ex_law, Law.ex_div_const, div_mul_eq_mul_div, le_div_iff₀ hn]
    linarith [mul_le_mul_of_nonneg_right (half.trans khintchine) (Real.sqrt_nonneg n)]
  · refine le_of_sq_le_sq ?_ zero_le_one
    rw [mul_pow, root, one_pow]
    exact (le_div_iff₀ hn).1 meanWeight_sq_le

theorem ex_weightedSign (m : ℝ) : ((weightedSign n m).ex fun x => x) = clip m * meanWeight n := by
  rw [← ex_randomSign_sgn, ← Law.ex_mul_const]
  exact (randomSign m).ex_congr fun x => (weight n).ex_const_mul (sgn x) fun ω => ω

theorem variance_weightedSign (m : ℝ) :
    ((weightedSign n m).variance fun x => x) = 1 / n - (clip m * meanWeight n) ^ 2 := by
  rw [Law.variance_eq, ex_weightedSign]
  simp only [weightedSign, Law.ex_bind, Law.ex_map, mul_pow, sgn_sq, one_mul, ex_weight_sq, Law.ex_const]

theorem subGaussian_weightedSign (inside : Prop) [Decidable inside] :
    (weightedSign n (if inside then 1 else 0)).SubGaussian (fun x => x) (1 / n) := by
  have lipschitz (g : ℝ → ℝ) (hg : ∀ x y, |g x - g y| ≤ |x - y|) :
      (law fun e : Fin n → Bool => g (∑ j, sgn (e j)) / n).SubGaussian (fun x => x) (1 / n) := by
    rw [law, unif_fun]
    refine ((Law.subGaussian_of_bounded_differences (fun _ => unif Bool) (fun e : Fin n → Bool => g (∑ j, sgn (e j)))
      (c := fun _ => 2) fun j e b => (hg _ _).trans ?_).div_const n).mono ?_
    · rw [← sum_sub_distrib, sum_eq_single_of_mem j (mem_univ _) fun k _ ne => by simp [ne]]
      exact (abs_sub _ _).trans (by norm_num)
    · rw [one_div, ← div_self_mul_self' (n : ℝ)]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_of_eq (by ring)
  split_ifs
  · exact weightedSign_one ▸ lipschitz abs abs_abs_sub_abs_le_abs_sub
  · simpa only [weightedSign_zero abs_one, one_mul] using lipschitz (fun x => x) fun _ _ => le_rfl

/-! ## Inner products -/

theorem ex_inner (Y : Finset (Fin n)) (w : Fin n → ℝ) :
    ((weightedRow Y).ex fun ξ => ∑ q, ξ q * w q) = meanWeight n * ∑ q ∈ Y, w q := by
  refine (Law.ex_pi_sum (fun q => weightedSign n (if q ∈ Y then 1 else 0)) univ fun q x => x * w q).trans ?_
  simp only [Law.ex_mul_const, ex_weightedSign]
  simp [apply_ite clip, clip_of_abs_le abs_one.le, mul_sum]

theorem variance_inner (Y : Finset (Fin n)) (w : Fin n → ℝ) :
    ((weightedRow Y).variance fun ξ => ∑ q, ξ q * w q) = (∑ q, w q ^ 2) / n - meanWeight n ^ 2 * ∑ q ∈ Y, w q ^ 2 := by
  refine (Law.variance_pi_sum (fun q => weightedSign n (if q ∈ Y then 1 else 0)) univ fun q x => x * w q).trans ?_
  rw [show ∑ q ∈ Y, w q ^ 2 = ∑ q, if q ∈ Y then w q ^ 2 else 0 by simp, sum_div, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun q _ => ?_
  simp only [mul_comm _ (w q), Law.variance_const_mul _ (fun x : ℝ => x), variance_weightedSign]
  by_cases h : q ∈ Y <;> simp only [h, ite_true, ite_false, clip_zero, clip_of_abs_le abs_one.le] <;> ring

theorem covariance_inner (Y : Finset (Fin n)) (w w' : Fin n → ℝ) :
    ((weightedRow Y).covariance (fun ξ => ∑ q, ξ q * w q) fun ξ => ∑ q, ξ q * w' q)
      = (∑ q, w q * w' q) / n - meanWeight n ^ 2 * ∑ q ∈ Y, w q * w' q := by
  have polarized := variance_inner Y fun q => w q + w' q
  simp only [mul_add, add_sq, sum_add_distrib, Law.variance_add, variance_inner, mul_assoc, ← mul_sum] at polarized
  linear_combination polarized / 2

/-- The scaled inner product is narrow and nearly centered, so it is hardly ever clipped. -/
theorem inner_concentrated (pos : 0 < α) (small : α ≤ 1 / 100) (hn : 0 < n) (sparse : Y.card ≤ 2 * √n)
    (hw : IsRow Y w) : (weightedRow Y).SubGaussian (fun ξ => α * ∑ q, ξ q * w q) (α ^ 2) ∧
      |(weightedRow Y).ex fun ξ => α * ∑ q, ξ q * w q| ≤ 1 / 2 := by
  constructor
  · simp only [mul_comm _ (w _)]
    refine ((Law.SubGaussian.pi_sum (S := univ) fun q _ =>
      (subGaussian_weightedSign (n := n) (q ∈ Y)).const_mul (w q)).const_mul α).mono ?_
    simp only [← sq_abs (w _), hw.sign]
    simp [hn.ne']
  · have high := (meanWeight_bounds hn).2
    have nonneg := meanWeight_nonneg (n := n)
    rw [Law.ex_const_mul, ex_inner, sum_congr rfl hw.clique, sum_const, nsmul_eq_mul, mul_one,
      abs_of_nonneg (by positivity)]
    have : meanWeight n * Y.card ≤ 2 := by linarith [mul_le_mul_of_nonneg_left sparse nonneg]
    linarith [mul_le_mul_of_nonneg_left this pos.le]

/-! ## The mean that a row gives to a vector -/

theorem abs_rowMean_le (α : ℝ) (ξ w : Fin n → ℝ) : |rowMean α ξ w| ≤ 1 / 2 := by
  rw [rowMean, abs_div, abs_two]
  linarith [abs_clip_le (α * ∑ q, ξ q * w q)]

/-- The lean that a row passes on when both it and the product of rows are +1 on `Y`. -/
def lean (α : ℝ) (Y : Finset (Fin n)) : ℝ := (weightedRow Y).ex fun ξ => rowMean α ξ fun _ => 1

/-- The other signs of the product do not matter. -/
theorem ex_rowMean (hw : IsRow Y w) : ((weightedRow Y).ex fun ξ => rowMean α ξ w) = lean α Y := by
  have symmetric : ((weightedRow Y).map fun ξ q => ξ q * w q) = weightedRow Y := by
    refine (Law.pi_map _ fun q x => x * w q).symm.trans (congrArg _ (funext fun q => Law.ext' fun φ => ?_))
    simp only [Law.ex_map, Law.ex_bind, mul_right_comm _ _ (w q)]
    exact hw.ex_sgn_mul q fun s => (weight n).ex fun ω => φ (s * ω)
  simpa only [Law.ex_map, rowMean, lean, mul_one] using congrArg (·.ex fun ξ => rowMean α ξ fun _ => 1) symmetric

theorem lean_empty : lean α (∅ : Finset (Fin n)) = 0 := by
  have odd := ex_rowMean (α := α) (Y := (∅ : Finset (Fin n))) (w := fun _ => -1) ⟨by simp, by simp⟩
  simp only [lean, rowMean, mul_neg, sum_neg_distrib, clip_neg, neg_div, Law.ex_neg] at odd ⊢
  linarith

/-- The lean depends only on the size of `Y`, so it is enough for the reduction to guess that size. -/
theorem tuning_card (α : ℝ) (Y : Finset (Fin n)) : tuning α n Y.card = α ^ 3 / lean α Y := by
  set first := univ.filter fun q : Fin n => q.val < Y.card
  obtain ⟨σ, image⟩ := Equiv.Perm.exists_map_finset_eq first Y
    (Fin.card_filter_val_lt.trans (min_eq_right (card_finset_fin_le Y)))
  have hσ (q : Fin n) : σ q ∈ Y ↔ q ∈ first := (Finset.ext_iff.1 image _).symm.trans (mem_map' σ.toEmbedding)
  have moved : ((weightedRow Y).map fun ξ q => ξ (σ q)) = weightedRow first :=
    (Law.pi_map_comp _ σ.injective).trans (by simp only [hσ, weightedRow])
  rw [tuning, ← moved, Law.ex_map]
  exact congrArg _ (Law.ex_congr _ fun ξ => by simp only [rowMean, mul_one, Equiv.sum_comp σ ξ])

/-- The lean is at least a fixed power of `α`. -/
theorem le_lean (pos : 0 < α) (small : α ≤ 1 / 100) (hn : 0 < n) (dense : α * √n ≤ Y.card)
    (sparse : Y.card ≤ 2 * √n) : α ^ 3 ≤ lean α Y := by
  obtain ⟨narrow, centered⟩ := inner_concentrated (w := fun _ => 1) pos small hn sparse ⟨by simp, by simp⟩
  have clipped := (abs_le.1 (abs_ex_clip_sub_le pos small narrow centered)).1
  rw [Law.ex_const_mul, ex_inner, sum_const, nsmul_eq_mul, mul_one] at clipped
  have nonneg := meanWeight_nonneg (n := n)
  have signal : α / 2 ≤ meanWeight n * Y.card := by
    linarith [mul_le_mul_of_nonneg_left dense nonneg, mul_le_mul_of_nonneg_left (meanWeight_bounds hn).1 pos.le]
  have cost : Real.exp (-1 / α) ≤ 6 * α ^ 3 := by
    rw [neg_div, Real.exp_neg, inv_le_comm₀ (by positivity) (by positivity)]
    simpa [Nat.factorial, div_eq_mul_inv] using Real.pow_div_factorial_le_exp (1 / α) (by positivity) 3
  simp only [lean, rowMean, Law.ex_div_const]
  linarith [mul_le_mul_of_nonneg_left signal pos.le, mul_le_mul_of_nonneg_left small (sq_nonneg α), sq_nonneg α]

theorem covariance_const_mul {Ω : Type} (μ : Law Ω) (c : ℝ) (X X' : Ω → ℝ) :
    (μ.covariance (fun ω => c * X ω) fun ω => c * X' ω) = c ^ 2 * μ.covariance X X' := by
  simp only [Law.covariance_eq, mul_mul_mul_comm c _ c, Law.ex_const_mul]
  ring

/-- Changing one of two variables a little changes their covariance a little. -/
private theorem abs_covariance_sub_le {Ω : Type} {μ : Law Ω} {X X' V : Ω → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (near : (μ.ex fun ω => (X' ω - X ω) ^ 2) ≤ ε ^ 2) (hV : μ.variance V ≤ 1) :
    |μ.covariance X' V - μ.covariance X V| ≤ ε := by
  have linear : μ.covariance X' V - μ.covariance X V = μ.covariance (fun ω => X' ω - X ω) V := by
    simp only [Law.covariance_eq, sub_mul, Law.ex_sub]; ring
  rw [linear]
  exact abs_le_of_sq_le_sq ((μ.covariance_sq_le _ _).trans <|
    (mul_le_of_le_one_right (μ.variance_nonneg _) hV).trans ((μ.variance_le_ex_sq _).trans near)) hε

/-- Nearly orthogonal vectors get nearly uncorrelated means. -/
theorem abs_covariance_rowMean_le (pos : 0 < α) (small : α ≤ 1 / 100) (hn : 0 < n) (sparse : Y.card ≤ 2 * √n)
    (hw : IsRow Y w) (hw' : IsRow Y w') :
    |(weightedRow Y).covariance (rowMean α · w) (rowMean α · w')|
      ≤ (|∑ q, w q * w' q| + 2 * √n) / n + Real.exp (-1 / α) := by
  set μ := weightedRow Y
  set X := fun ξ : Fin n → ℝ => α * ∑ q, ξ q * w q
  set X' := fun ξ : Fin n → ℝ => α * ∑ q, ξ q * w' q
  have hα : α ^ 2 ≤ 1 := pow_le_one₀ pos.le (by linarith)
  have linear : |μ.covariance X X'| ≤ (|∑ q, w q * w' q| + 2 * √n) / n := by
    have inside : ∑ q ∈ Y, w q * w' q = Y.card :=
      (sum_congr rfl fun q hq => by rw [hw.clique q hq, hw'.clique q hq, mul_one]).trans (by simp)
    rw [covariance_const_mul, covariance_inner, inside, abs_mul, abs_sq, add_div]
    refine (mul_le_of_le_one_left (abs_nonneg _) hα).trans ((abs_sub _ _).trans (add_le_add ?_ ?_))
    · rw [abs_div, Nat.abs_cast]
    · rw [abs_mul, abs_sq, Nat.abs_cast, ← one_div_mul_eq_div]
      exact mul_le_mul meanWeight_sq_le sparse (Nat.cast_nonneg _) (by positivity)
  obtain ⟨narrow, centered⟩ := inner_concentrated pos small hn sparse hw
  obtain ⟨narrow', centered'⟩ := inner_concentrated pos small hn sparse hw'
  have first := abs_covariance_sub_le (V := fun ξ => clip (X' ξ)) (Real.exp_pos _).le
    (ex_clip_sub_sq_le pos small narrow centered) (μ.ex_sub_ex_sq_le fun _ => abs_clip_le _)
  have spread : μ.variance X ≤ 1 := by
    refine (Law.variance_const_mul _ _ α).trans_le (mul_le_one₀ hα (Law.variance_nonneg _ _) ?_)
    refine (variance_inner Y w).trans_le ((sub_le_self _ (by positivity)).trans ?_)
    simp only [← sq_abs (w _), hw.sign]
    simp [hn.ne']
  have second := abs_covariance_sub_le (Real.exp_pos _).le (ex_clip_sub_sq_le pos small narrow' centered') spread
  have halved : μ.covariance (rowMean α · w) (rowMean α · w')
      = (μ.covariance (fun ξ => clip (X ξ)) fun ξ => clip (X' ξ)) / 4 := by
    simp only [Law.covariance_eq, rowMean, div_mul_div_comm, Law.ex_div_const, X, X']; ring
  rw [Law.covariance_comm _ _ X, Law.covariance_comm _ _ X] at second
  obtain ⟨_, _⟩ := abs_le.1 first
  obtain ⟨_, _⟩ := abs_le.1 second
  obtain ⟨_, _⟩ := abs_le.1 linear
  exact halved ▸ abs_le.2 ⟨by linarith, by linarith⟩

end CliqueToHypergraph.Forgery
