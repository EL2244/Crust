import CliqueToHypergraph.Ladder.Odd
import CliqueToHypergraph.Signs.Clipping
import Shared.Probability.Concentration.Chebyshev

/-!
# From one score to the next (Section 3.1)

For a vertex `v` of a new part, we twist the input by the row of `v` on some of the old parts, and average the old score
over all twists. If `v` is in the clique, its row is +1 there and every twist responds like the old score. Otherwise the
twists are uncorrelated and their average is small.
-/

noncomputable section

namespace CliqueToHypergraph

open Finset

variable {h n : ℕ} {α : ℝ} {g : Row h n → ℝ}

/-- The row of `v` on those earlier parts that `U` selects, and +1 elsewhere. -/
def twist (H : InnerGraph h n) (v : Inner h n) (U : Fin h → Bool) : Row h n :=
  fun u => if earlier : u.1 < v.1 then !U u.1 || H ⟨(v, u), earlier⟩ else true

/-- The average of `g` over the twists by the row of `v`. -/
def twisted (g : Row h n → ℝ) (H : InnerGraph h n) (v : Inner h n) (y : Row h n) : ℝ :=
  (unif (Fin h → Bool)).ex fun U => g (times (twist H v U) y)

/-- The score that is built on `g` with the new part `a`. -/
def nextScore (α : ℝ) (a : Fin h) (g : Row h n → ℝ) (H : InnerGraph h n) (y : Row h n) : ℝ :=
  clip (∑ v, α / √n * twisted g H (a, v) y * sgn (y (a, v)))

theorem IsOdd.twisted {a : ℕ} (hg : IsOdd a g) (H : InnerGraph h n) (v : Inner h n) : IsOdd a (twisted g H v) :=
  ⟨fun y y' same => Law.ex_congr _ fun U => hg.reads fun u hu => by simp only [times, same u hu],
    fun b hb y => (Law.ex_congr _ fun U => by rw [negatePart, times_comm]; exact hg.odd b hb _).trans (Law.ex_neg _ _)⟩

variable {a : Fin h}

theorem IsOdd.nextScore (hg : IsOdd a g) (α : ℝ) (H : InnerGraph h n) : IsOdd (a + 1) (nextScore α a g H) := by
  refine ⟨fun y y' same => congrArg clip (sum_congr rfl fun v _ => ?_), fun b hb y => ?_⟩
  · rw [(hg.twisted H _).reads fun u hu => same u (Nat.lt_succ_of_lt hu), same (a, v) (Nat.lt_succ_self _)]
  unfold CliqueToHypergraph.nextScore
  rw [← clip_neg, ← sum_neg_distrib]
  refine congrArg clip (sum_congr rfl fun v _ => ?_)
  obtain rfl | ne := eq_or_ne a b
  · rw [(hg.twisted H _).reads (x := negatePart a y) (y := y) fun u hu => by
      simp [negatePart, times, (Fin.lt_def.2 hu).ne]]
    simp [negatePart, times]
  · rw [(hg.twisted H _).odd b (by have := Fin.val_ne_of_ne ne; omega)]
    simp [negatePart, times, ne]

/-- The signs on the new part are independent of their coefficients. -/
theorem ex_nextScore (hg : IsOdd a g) (H : InnerGraph h n) (m : Inner h n → ℝ) (φ : ℝ → ℝ) :
    ((signs m).ex fun y => φ (nextScore α a g H y)) = (signs m).ex fun y =>
      (signs fun v => m (a, v)).ex fun z => φ (clip (∑ v, α / √n * twisted g H (a, v) y * sgn (z v))) := by
  rw [← signs_map_comp m (Prod.mk_right_injective a)]
  conv_lhs => rw [signs, ← Law.pi_resample _ fun u : Inner h n => u.1 = a]
  refine Law.ex_congr (signs m) fun y => Law.ex_congr (signs m) fun z =>
    congrArg φ (congrArg clip (sum_congr rfl fun v _ => ?_))
  rw [(hg.twisted H _).reads (y := y) fun u hu => ite_eq_right (Fin.lt_def.2 hu).ne]
  simp

/-- A sum of independent signs with small coefficients is hardly affected by clipping. -/
theorem le_ex_clip_sum (pos : 0 < α) (small : α ≤ 1 / 100) {c m : Fin n → ℝ} (hc : ∑ v, c v ^ 2 ≤ α ^ 2)
    (hm : ∀ v, |m v| ≤ 1) (centered : |∑ v, c v * m v| ≤ 1 / 2) :
    ∑ v, c v * m v - Real.exp (-1 / α) ≤ (signs m).ex fun z => clip (∑ v, c v * sgn (z v)) := by
  have mean : ((signs m).ex fun z => ∑ v, c v * sgn (z v)) = ∑ v, c v * m v := by
    simp only [Law.ex_sum, Law.ex_const_mul, ex_signs_sgn, clip_of_abs_le (hm _)]
  have narrow : (signs m).SubGaussian (fun z => ∑ v, c v * sgn (z v)) (∑ v, |c v| ^ 2) :=
    .pi_sum (X := fun v b => c v * sgn b) fun v _ => Law.subGaussian_of_abs_le fun b _ => by simp [abs_mul]
  have := abs_ex_clip_sub_le pos small (narrow.mono (by simpa only [sq_abs] using hc)) (mean ▸ centered)
  linarith [(abs_le.1 this).1]

/-- **Lemma 5.8, one step.** The response shrinks by a fixed power of `α`. -/
theorem le_response_nextScore (pos : 0 < α) (small : α ≤ 1 / 100) (hn : 0 < n) (hg : IsOdd a g)
    (bounded : ∀ y, |g y| ≤ 1) {Y : Finset (Inner h n)} {H : InnerGraph h n}
    (clique : ∀ e : InnerPair h n, e.1.1 ∈ Y → e.1.2 ∈ Y → H e) (dense : α * √n ≤ (inPart Y a).card)
    (sparse : (inPart Y a).card ≤ 2 * √n) {η : ℝ} (η0 : 0 ≤ η) (η1 : η ≤ 1) (responds : 0 ≤ response η (· ∈ Y) g) :
    α ^ 2 * η * response η (· ∈ Y) g - Real.exp (-1 / α) ≤ response η (· ∈ Y) (nextScore α a g H) := by
  have root : 0 < √n := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  have scale : 0 < α / √n := div_pos pos root
  have coeff (v y) : |α / √n * twisted g H (a, v) y| ≤ α / √n := by
    rw [abs_mul, abs_of_pos scale]
    exact mul_le_of_le_one_right scale.le (Law.abs_ex_le_const _ fun _ => bounded _)
  have on_clique (c : Fin n → ℝ) : ∑ v, c v * (if (a, v) ∈ Y then η else 0) = (∑ v ∈ inPart Y a, c v) * η := by
    simp only [inPart, sum_filter, sum_mul, mul_ite, ite_mul, mul_zero, zero_mul]
  have same (v) (hv : v ∈ inPart Y a) : response η (· ∈ Y) (twisted g H (a, v)) = response η (· ∈ Y) g := by
    simp only [response, planted_eq]
    refine (Law.ex_comm _ _ _).trans ((Law.ex_congr _ fun U => ex_signs_times _ (fun u flipped => ite_eq_right fun hu => ?_)
      g).trans (Law.ex_const _ _))
    unfold twist at flipped
    split_ifs at flipped with earlier
    simp [clique ⟨((a, v), u), earlier⟩ (mem_filter.1 hv).2 hu] at flipped
  calc _ ≤ (inPart Y a).card * (α / √n * response η (· ∈ Y) g) * η - Real.exp (-1 / α) := by
        rw [show α ^ 2 * η * response η (· ∈ Y) g = α * √n * (α / √n * response η (· ∈ Y) g) * η by field_simp]
        gcongr
    _ = response η (· ∈ Y) fun y => (∑ v ∈ inPart Y a, α / √n * twisted g H (a, v) y) * η - Real.exp (-1 / α) := by
        rw [← nsmul_eq_mul, ← sum_const, ← sum_congr rfl fun v hv => congrArg (α / √n * ·) (same v hv)]
        simp only [response, Law.ex_sub, Law.ex_const, Law.ex_mul_const, Law.ex_sum, Law.ex_const_mul]
    _ ≤ _ := ?_
  simp only [response, planted_eq]
  refine (Law.ex_mono _ fun y => ?_).trans_eq (ex_nextScore hg H _ id).symm
  rw [← on_clique]
  refine le_ex_clip_sum pos small ?_ (fun v => by split_ifs <;> simp [abs_of_nonneg η0, η1]) ?_
  · refine (sum_le_sum fun v _ => sq_le_sq' (abs_le.1 (coeff v y)).1 (abs_le.1 (coeff v y)).2).trans_eq ?_
    have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow, Real.sq_sqrt n.cast_nonneg]
    field_simp
  · rw [on_clique, abs_mul, abs_of_nonneg η0]
    calc _ ≤ (inPart Y a).card * (α / √n) := (mul_le_of_le_one_right (abs_nonneg _) η1).trans <|
          (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun v _ => coeff v y).trans_eq (by simp))
      _ ≤ 2 * √n * (α / √n) := by gcongr
      _ = 2 * α := by field_simp
      _ ≤ 1 / 2 := by linarith

/-- The terms of the next score are orthogonal. -/
theorem normSq_nextScore_le (hg : IsOdd a g) (α : ℝ) (H : InnerGraph h n) :
    normSq (nextScore α a g H) ≤ α ^ 2 / n * ∑ v, normSq (twisted g H (a, v)) := by
  have orthogonal (c : Fin n → ℝ) : ((signs fun _ => 0).ex fun z => (∑ v, c v * sgn (z v)) ^ 2) = ∑ v, c v ^ 2 := by
    have := Law.variance_pi_sum (fun _ : Fin n => randomSign 0) univ fun v b => c v * sgn b
    simpa [Law.variance_eq, ← signs.eq_1, Law.ex_sum, Law.ex_const_mul, ex_signs_sgn, mul_pow] using this
  have shrinks (x : ℝ) : clip x ^ 2 ≤ x ^ 2 := sq_le_sq.2 (by simpa using abs_clip_sub_clip_le x 0)
  simp only [normSq, ← signs_zero]
  rw [ex_nextScore hg H _ (· ^ 2)]
  refine (Law.ex_mono _ fun y => (Law.ex_mono _ fun z => shrinks _).trans_eq (orthogonal _)).trans_eq ?_
  simp only [mul_pow, div_pow, Real.sq_sqrt n.cast_nonneg, Law.ex_sum, Law.ex_const_mul, mul_sum]

end CliqueToHypergraph
