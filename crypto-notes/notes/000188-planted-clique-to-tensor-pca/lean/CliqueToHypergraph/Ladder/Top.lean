import CliqueToHypergraph.Clique.Rich
import Shared.Probability.Concentration.Chernoff

/-!
# The top of the ladder finds the clique

A score whose response stands far above its noise needs no solver. We score a noisy copy of the row of each vertex, and
mark the vertex with a probability equal to the size of the score.
-/

noncomputable section

namespace CliqueToHypergraph

open Finset

variable {A : Type} [Fintype A] {n : ℕ}

/-- Mark vertices independently, those of `Y` with probability at least `σ` and the others with probability at most `ε`.
If the first kind stand out on average, the marked set is nearly always rich. -/
theorem pr_rich_of_independent (mark : Fin n → Law Bool) (Y : Finset (Fin n)) {σ ε T : ℝ} (hT : 1 ≤ T) (hε : 0 < ε)
    (inside : ∀ v ∈ Y, σ ≤ (mark v).pr (· = true)) (outside : ∀ v ∉ Y, (mark v).pr (· = true) ≤ ε)
    (many : 2000 * T ≤ σ * Y.card) (quiet : 2000 * T * (n * ε) ≤ (σ * Y.card) ^ 2) :
    0.99 ≤ (Law.pi mark).pr fun V => Rich T Y (marked V) := by
  have mean : σ * Y.card ≤ ∑ v ∈ Y, (mark v).pr (· = true) := le_trans (by simp [mul_comm]) (sum_le_sum inside)
  generalize σ * Y.card = m at *
  have hm : 0 < m := by linarith
  have few_true := ((Law.subPoisson_count mark Y fun _ b => b = true).half mean hm.le).trans <|
    show Real.exp (-(m / 8)) ≤ 1 / 200 by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (m / 8)])
  have many_false : ((Law.pi mark).pr fun V => m ^ 2 / (8 * T) ≤ ((Yᶜ.filter fun v => V v).card : ℝ)) ≤ 1 / 200 := by
    have limit : 0 < m ^ 2 / (8 * T) := by positivity
    refine (Law.pr_ge_le _ (fun _ => Nat.cast_nonneg _) limit).trans ((div_le_iff₀ limit).2 ?_)
    rw [Law.ex_card_filter]
    calc _ ≤ ∑ _v ∈ Yᶜ, ε :=
          sum_le_sum fun v hv => (Law.pr_pi_apply mark v (· = true)).trans_le (outside v (mem_compl.1 hv))
      _ ≤ ∑ _v : Fin n, ε := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => hε.le
      _ = n * ε := by simp
      _ ≤ _ := by rw [← mul_div_assoc, le_div_iff₀ (by linarith)]; linarith [sq_nonneg m]
  suffices h : ((Law.pi mark).pr fun V => ¬ Rich T Y (marked V)) ≤ 1 / 200 + 1 / 200 by rw [Law.pr_not] at h; linarith
  refine (Law.pr_le_add _ fun V => ?_).trans (add_le_add few_true many_false)
  contrapose!
  rintro ⟨hits, errors⟩
  refine rich_of_few_outside (k := m) (by linarith) (by linarith) ?_ ?_
  · simpa only [marked, filter_inter, univ_inter] using hits.le
  · simpa only [sdiff_eq_inter_compl, marked, filter_inter, univ_inter] using errors.le

/-- Keep each sign of the row of `v` with probability `η`, score the result, and toss a coin. -/
def markByScore (η : ℝ) (f : (A → Bool) → ℝ) (rows : Fin n × A → Bool) : Law (Fin n → Bool) :=
  Law.pi fun v => (signs fun u => η * sgn (rows (v, u))).bind fun y => coin |f y|

/-- The noisy row of a vertex of the clique has the law that defines the response, and any other is uniform. -/
theorem planted_bind_markByScore {η : ℝ} (hη : |η| ≤ 1) (f : (A → Bool) → ℝ) (Y : Finset (Fin n)) (YA : Finset A) :
    (planted 1 fun x : Fin n × A => x.1 ∈ Y ∧ x.2 ∈ YA).bind (markByScore η f) =
      Law.pi fun v => (planted η fun u => v ∈ Y ∧ u ∈ YA).bind fun y => coin |f y| := by
  classical
  rw [planted_eq, signs, Law.pi_uncurry, Law.map_bind]
  refine (Law.pi_bind _ fun _ (row : A → Bool) => (signs fun u => η * sgn (row u)).bind fun y => coin |f y|).symm.trans
    (congrArg _ (funext fun v => ?_))
  rw [← Law.bind_bind, pi_bind_signs _ (m := fun _ b => η * sgn b) (by simp [abs_mul, hη]), planted_eq]
  congr 2 with u
  rw [Law.ex_const_mul, ex_randomSign_sgn]
  split_ifs <;> simp [clip_of_abs_le]

/-- A score with response `σ` and mean square `ε²` marks a rich set, if `ε` is small enough. -/
theorem le_pr_rich_markByScore {η σ ε T : ℝ} {f : (A → Bool) → ℝ} {Y : Finset (Fin n)} {YA : Finset A} (hη : |η| ≤ 1)
    (hT : 1 ≤ T) (hε : 0 < ε) (bounded : ∀ y, |f y| ≤ 1) (responds : σ ≤ |response η (· ∈ YA) f|)
    (noise : normSq f ≤ ε ^ 2) (many : 2000 * T ≤ σ * Y.card) (quiet : 2000 * T * (n * ε) ≤ (σ * Y.card) ^ 2) :
    0.99 ≤ (planted 1 fun x : Fin n × A => x.1 ∈ Y ∧ x.2 ∈ YA).ex fun rows =>
      (markByScore η f rows).pr fun V => Rich T Y (marked V) := by
  rw [← Law.pr_bind, planted_bind_markByScore hη]
  refine pr_rich_of_independent _ Y hT hε (fun v hv => ?_) (fun v hv => ?_) many quiet <;>
    simp only [Law.pr_bind, pr_coin (abs_nonneg _) (bounded _), hv, true_and, false_and]
  · exact responds.trans (Law.abs_ex_le _ _)
  · rw [planted_eq]
    simp only [ite_false, signs_zero]
    exact le_of_pow_le_pow_left₀ two_ne_zero hε.le
      ((Law.ex_sq_le _ _).trans (by simpa only [sq_abs, normSq] using noise))

end CliqueToHypergraph
