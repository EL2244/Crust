import LinearLength.Background.Hypergraph
import Shared.Probability.Basic
import Shared.Probability.Concentration.McDiarmid

/-!
# Counting the edges at which something happens

A uniform value is drawn for each unknown. Then each edge makes a choice of its own, whose law depends on the values of
its unknowns. The number of edges whose choice has some property is a function of independent choices, none of which
changes it by more than the degree. By the bounded differences inequality, that number is close to its mean.
-/

noncomputable section

namespace LinearLength.Hypergraph
open Finset Real

variable {k D : ℕ} {H : Hypergraph k} {α β : Type} [Finite α] [Nonempty α]

/-- The choices of all the edges, if the edge `e` draws from `μ e a` when its unknowns have the values `a`. -/
def choices (H : Hypergraph k) (μ : H.Edge → (Fin k → α) → Law β) : Law (H.Edge → β) :=
  (unif (H.Unknown → α)).bind fun A => Law.pi fun e => μ e fun i => A (H.unknown e i)

/-- The values of the unknowns of one edge are uniform. -/
theorem law_values (e : H.Edge) : law (fun (A : H.Unknown → α) i => A (H.unknown e i)) = unif (Fin k → α) := by
  rw [← unif_map, unif_fun, unif_fun]
  exact Law.pi_map_comp _ (H.distinct e)

/-- In a sum with one term for each edge, the value of an unknown affects only the terms of its own edges. -/
theorem DegreeAtMost.subGaussian_sum (degree : H.DegreeAtMost D) (f : H.Edge → (Fin k → α) → ℝ)
    (range : ∀ e a, 0 ≤ f e a ∧ f e a ≤ 1) :
    (unif (H.Unknown → α)).SubGaussian (fun A => ∑ e, f e fun i => A (H.unknown e i)) (k * D * H.M / 4) := by
  classical
  rw [unif_fun]
  refine (Law.subGaussian_of_bounded_differences _ _ (c := fun v => #(H.edgesAt v)) fun v A a => ?change).mono ?squares
  case change =>
    rw [← sum_sub_distrib, ← sum_subset (subset_univ (H.edgesAt v)) fun e _ away => by simp_all]
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ 1 fun e _ => ?_).trans_eq (by simp))
    have bounded (a b) : f e a - f e b ≤ 1 := by linarith [(range e a).2, (range e b).1]
    exact abs_sub_le_iff.2 ⟨bounded .., bounded ..⟩
  case squares =>
    have squares : ∑ v, #(H.edgesAt v) ^ 2 ≤ k * D * H.M := by
      rw [mul_right_comm, ← sum_card_edgesAt, sum_mul]
      exact sum_le_sum fun v _ => (sq _).trans_le (Nat.mul_le_mul_left _ (degree v))
    exact div_le_div_of_nonneg_right (by exact_mod_cast squares) (by norm_num)

variable (μ : H.Edge → (Fin k → α) → Law β) (P : H.Edge → β → Prop) [∀ e, DecidablePred (P e)]

/-- The mean number of edges with the property `P` is found one edge at a time. -/
theorem ex_count :
    (H.choices μ).ex (fun y => #{e | P e (y e)}) = ∑ e, ((unif (Fin k → α)).bind (μ e)).pr (P e) := by
  rw [Law.ex_card_filter]
  refine sum_congr rfl fun e _ => ?_
  simp only [choices, Law.pr_bind, Law.pr_pi_apply]
  exact ex_unif_comp (law_values e) fun a => (μ e a).pr (P e)

/-- That number varies by `O(√M)`. One term comes from the values of the unknowns, and one from the edges' choices. -/
theorem DegreeAtMost.subGaussian_count (degree : H.DegreeAtMost D) :
    (H.choices μ).SubGaussian (fun y => #{e | P e (y e)}) (k * D * H.M / 4 + H.M / 4) := by
  refine .bind ?unknowns fun A _ => ?edges
  case unknowns =>
    simp only [Law.ex_card_filter, Law.pr_pi_apply]
    exact degree.subGaussian_sum (fun e a => (μ e a).pr (P e)) fun _ _ => ⟨Law.pr_nonneg .., Law.pr_le_one ..⟩
  case edges =>
    simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    refine (Law.SubGaussian.pi_sum (X := fun e b => if P e b then 1 else 0) fun e _ =>
      Law.subGaussian_of_bounded (l := 0) (u := 1) fun b _ => by split_ifs <;> norm_num).mono ?_
    simp [M, div_eq_mul_inv]

theorem tail_exponent (k D M : ℕ) (τ : ℝ) :
    (τ * M) ^ 2 / (2 * (k * D * M / 4 + M / 4)) = 2 * τ ^ 2 / (k * D + 1) * M := by
  obtain rfl | pos := M.eq_zero_or_pos
  · simp
  · field_simp
    ring

variable {μ P} {p τ : ℝ}

/-- If each edge has the property with probability at least `p`, then it is unlikely that far fewer than `p M` do. -/
theorem DegreeAtMost.pr_few_le (degree : H.DegreeAtMost D) (likely : ∀ e, p ≤ ((unif _).bind (μ e)).pr (P e))
    (nonneg : 0 ≤ τ) :
    (H.choices μ).pr (fun y => #{e | P e (y e)} ≤ (p - τ) * H.M) ≤ exp (-(2 * τ ^ 2 / (k * D + 1) * H.M)) := by
  have mean : H.M * p ≤ _ := (nsmul_eq_mul ..).ge.trans (card_nsmul_le_sum univ _ p fun e _ => likely e)
  rw [← tail_exponent]
  refine (Law.pr_mono _ fun y few => ?_).trans ((degree.subGaussian_count μ P).lower (by positivity))
  rw [ex_count]
  linarith

/-- If each edge has the property with probability at most `p`, then it is unlikely that far more than `p M` do. -/
theorem DegreeAtMost.pr_many_le (degree : H.DegreeAtMost D) (unlikely : ∀ e, ((unif _).bind (μ e)).pr (P e) ≤ p)
    (nonneg : 0 ≤ τ) :
    (H.choices μ).pr (fun y => (p + τ) * H.M ≤ #{e | P e (y e)}) ≤ exp (-(2 * τ ^ 2 / (k * D + 1) * H.M)) := by
  have mean : _ ≤ H.M * p := (sum_le_card_nsmul univ _ p fun e _ => unlikely e).trans (nsmul_eq_mul ..).le
  rw [← tail_exponent]
  refine (Law.pr_mono _ fun y many => ?_).trans ((degree.subGaussian_count μ P).upper (by positivity))
  rw [ex_count]
  linarith

end LinearLength.Hypergraph
