import ShortCollisions.Runs.Tails

/-!
# Learning from a conversation in which nothing was found

A conversation is a function `talk` of the targets. After hearing one, Bob knows the *cell* of tuples that lead to it. A vertex that
the selector would have noticed is rare in that cell, and `absence` measures how rare. Its mean over the conversations,
`noticed`, is the sum of squared Hellinger distances that the paper calls `h`. This file proves the paper's three inequalities:

* a short conversation notices few vertices (`ex_noticed_le`);
* a vertex that is preferred is noticed (`preference_le_noticed`);
* `absence` has small variance (`ex_absence_sq_le`).
-/

noncomputable section
namespace ShortCollisions.Selection
open Real Fintype

variable {R V ι Talk : Type} [Fintype R] [Nonempty R] [Fintype V] [Fintype ι] (vertex : R → V)

/-- How much likelier it is in the cell that target `i` is the vertex `v`. -/
def likelihood (cell : (ι → R) → Prop) (i : ι) (v : V) : ℝ := card V * ((unif (ι → R)).cond cell).pr fun y => vertex (y i) = v

/-- The evidence that `v` was not among the targets. It is `D` if `v` occurs nowhere in the cell. -/
def absence (cell : (ι → R) → Prop) (v : V) : ℝ := ∑ i, (1 - √(likelihood vertex cell i v))

/-- How much the presence of `v` among the targets would change the conversation. -/
def noticed (talk : (ι → R) → Talk) (v : V) : ℝ := (unif (ι → R)).ex fun y₀ => absence vertex (talk · = talk y₀) v

theorem likelihood_nonneg (cell : (ι → R) → Prop) (i : ι) (v : V) : 0 ≤ likelihood vertex cell i v :=
  mul_nonneg (Nat.cast_nonneg _) (Law.pr_nonneg _ _)

theorem absence_le (cell : (ι → R) → Prop) (v : V) : absence vertex cell v ≤ card ι :=
  (Finset.sum_le_sum fun _ _ => sub_le_self 1 (sqrt_nonneg _)).trans (by simp)

variable [Nonempty V]

theorem ex_likelihood_mul (cell : (ι → R) → Prop) (i : ι) (φ : V → ℝ) :
    ((unif V).ex fun v => likelihood vertex cell i v * φ v) = ((unif (ι → R)).cond cell).ex fun y => φ (vertex (y i)) := by
  rw [← Law.ex_map _ (fun y : ι → R => vertex (y i)) φ, Law.ex_eq_sum (Law.map _ _), ex_unif]
  simp only [likelihood, mul_assoc, ← Finset.mul_sum, Law.pr_map]
  exact mul_div_cancel_left₀ _ (Nat.cast_pos.2 card_pos).ne'

/-- **A cell that is not tiny can miss only a few vertices.** This is superadditivity of information, for one cell. -/
theorem ex_absence_le (uniform : law vertex = unif V) {cell : (ι → R) → Prop} (pos : 0 < (unif (ι → R)).pr cell) :
    (unif V).ex (absence vertex cell) ≤ -log ((unif (ι → R)).pr cell) := by
  let r := likelihood vertex cell
  have nonneg (i v) : 0 ≤ r i v := likelihood_nonneg vertex cell i v
  have mean (i) : (unif V).ex (r i) = 1 := by simpa using ex_likelihood_mul vertex cell i fun _ => 1
  -- A bounded substitute for the logarithm of the likelihood.
  let score (i : ι) (v : V) : ℝ := 1 - ((1 + r i v) / 2)⁻¹
  have tail : ExpTail fun y : ι → R => ∑ i, score i (vertex (y i)) := by
    simp only [ExpTail, exp_sum]
    rw [ex_unif_prod fun i (a : R) => exp (score i (vertex a))]
    refine Finset.prod_le_one₀ (fun _ _ => Law.ex_nonneg _ _ fun _ => (exp_pos _).le) fun i _ => ?_
    rw [ex_unif_comp uniform fun v => exp (score i v)]
    refine (Law.ex_mono _ (ψ := fun v => (1 + r i v) / 2) fun v => ?_).trans ?_
    · have pos : 0 < (1 + r i v) / 2 := by linarith [nonneg i v]
      exact (exp_le_exp.2 (one_sub_inv_le_log_of_pos pos)).trans (exp_log pos).le
    · rw [Law.ex_div_const, Law.ex_add, Law.ex_const, mean]; norm_num
  refine le_trans ?_ ((dense_cond (W := cell) (by rw [neg_neg, exp_log pos])).ex_le tail)
  unfold absence
  rw [Law.ex_sum, Law.ex_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← ex_likelihood_mul vertex cell i (score i)]
  calc ((unif V).ex fun v => 1 - √(r i v)) = (unif V).ex fun v => r i v - √(r i v) := by
        rw [Law.ex_sub, Law.ex_sub, Law.ex_const, mean]
    _ ≤ (unif V).ex fun v => r i v * (1 - ((1 + r i v) / 2)⁻¹) := Law.ex_mono _ fun v => by
        have square := mul_self_sqrt (nonneg i v)
        have : r i v / ((1 + r i v) / 2) ≤ √(r i v) := by
          rw [div_le_iff₀ (by linarith [nonneg i v])]
          have := mul_le_mul_of_nonneg_left (show √(r i v) ≤ (1 + r i v) / 2 by nlinarith [sq_nonneg (1 - √(r i v))])
            (sqrt_nonneg (r i v))
          linarith
        rw [mul_sub, ← div_eq_mul_inv]
        linarith

/-- The entropy of a random set is at most the expected length of its description. -/
theorem entropy_le {Y H : Type} [Fintype H] (μ : Law Y) (talk : Y → H → Prop) {L : ℝ} (small : card H ≤ exp L) :
    (μ.ex fun y => -log (μ.pr (talk · = talk y))) ≤ L * (μ.ex fun y => count (talk y)) + 1 := by
  have total : (μ.ex fun y => exp (-(L * count (talk y))) / μ.pr (talk · = talk y)) ≤ exp 1 := by
    refine le_trans (le_of_eq ?_) (kraft small (μ.map talk).support)
    refine ((μ.map talk).ex_eq_sum_support fun t => exp (-(L * count t)) / (μ.map talk).mass t).trans ?_
    exact Finset.sum_congr rfl fun t ht => mul_div_cancel₀ _ (Law.mass_pos ht).ne'
  have jensen := (μ.jensen_exp fun y => -(L * count (talk y)) - log (μ.pr (talk · = talk y))).trans
    ((μ.ex_congr_support fun y hy => by rw [exp_sub, exp_log (Law.pr_fiber_pos talk hy)]).le.trans total)
  simp only [exp_le_exp, Law.ex_sub, Law.ex_neg, Law.ex_const_mul] at jensen ⊢
  linarith

variable {vertex} (uniform : law vertex = unif V)
include uniform

/-- **A short conversation notices few vertices.** -/
theorem ex_noticed_le {H : Type} [Fintype H] (talk : (ι → R) → H → Prop) {L : ℝ} (small : card H ≤ exp L) :
    (unif V).ex (noticed vertex talk) ≤ L * ((unif (ι → R)).ex fun y => count (talk y)) + 1 :=
  (Law.ex_comm _ _ _).le.trans ((Law.ex_mono _ fun y =>
    ex_absence_le vertex uniform (Law.pr_fiber_pos talk (mem_support_unif y))).trans (entropy_le _ talk small))

variable (talk : (ι → R) → Talk) (v : V)

/-- Likelihoods have mean one, so `noticed` is a sum of squares. -/
theorem noticed_eq : 2 * noticed vertex talk v =
    (unif (ι → R)).ex fun y₀ => ∑ i, (1 - √(likelihood vertex (talk · = talk y₀) i v)) ^ 2 := by
  simp only [noticed, absence, Law.ex_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have mean : ((unif (ι → R)).ex fun y₀ => likelihood vertex (talk · = talk y₀) i v) = 1 := by
    have total := congrArg (Law.pr · fun y => vertex (y i) = v) ((unif (ι → R)).map_bind_cond talk)
    simp only [Law.pr_bind, Law.ex_map] at total
    simp only [likelihood, Law.ex_const_mul, total]
    rw [unif_fun, Law.pr_pi_apply (fun _ : ι => unif R) i (vertex · = v), pr_unif_comp uniform (· = v), pr_unif_eq]
    exact mul_one_div_cancel (Nat.cast_pos.2 card_pos).ne'
  have square (cell : (ι → R) → Prop) : (1 - √(likelihood vertex cell i v)) ^ 2 =
      2 * (1 - √(likelihood vertex cell i v)) + (likelihood vertex cell i v - 1) := by
    linear_combination mul_self_sqrt (likelihood_nonneg vertex cell i v)
  simp only [square, Law.ex_add, Law.ex_const_mul, Law.ex_sub, Law.ex_const, mean, sub_self, add_zero]

theorem noticed_nonneg : 0 ≤ noticed vertex talk v := by
  have := (Law.ex_nonneg _ _ fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _).trans (noticed_eq uniform talk v).ge
  linarith

/-- **The evidence has small variance.** -/
theorem ex_absence_sq_le :
    ((unif (ι → R)).ex fun y₀ => absence vertex (talk · = talk y₀) v ^ 2) ≤ card ι * (2 * noticed vertex talk v) := by
  rw [noticed_eq uniform, ← Law.ex_const_mul]
  exact Law.ex_mono _ fun _ => sq_sum_le_card_mul_sum_sq

/-- **A vertex that is preferred is noticed**, provided that the conversation says which target was selected. -/
theorem preference_le_noticed (sixteen : 16 ≤ card V) {selects : (ι → R) → Prop}
    (announced : ∀ y₀, selects y₀ → ∃ i, ∀ y, talk y = talk y₀ → vertex (y i) = v) :
    card V * (unif (ι → R)).pr selects ≤ 4 * noticed vertex talk v := by
  suffices h : card V / 2 * (unif (ι → R)).pr selects ≤ 2 * noticed vertex talk v by linarith
  rw [noticed_eq uniform, ← ex_ind, ← Law.ex_const_mul]
  refine Law.ex_mono _ fun y₀ => ?_
  by_cases h : selects y₀
  · obtain ⟨i, sure⟩ := announced y₀ h
    have certain : likelihood vertex (talk · = talk y₀) i v = card V := by
      rw [likelihood, Law.pr_eq_one_iff.2 fun y hy =>
        sure y ((Law.mem_support_cond (pr_unif_pos (E := (talk · = talk y₀)) ⟨y₀, rfl⟩)).1 hy).2, mul_one]
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => (1 - √(likelihood vertex (talk · = talk y₀) i v)) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    have large : (16 : ℝ) ≤ card V := by exact_mod_cast sixteen
    simp only [certain, ind_of h]
    nlinarith [mul_self_sqrt (Nat.cast_nonneg (α := ℝ) (card V)), sq_nonneg (√(card V : ℝ) - 4)]
  · rw [ind_of_not h, mul_zero]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _

end ShortCollisions.Selection
