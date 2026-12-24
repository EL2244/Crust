import MirrorTheory.Greedy.OnePoint
import MirrorTheory.Greedy.Products
/-!
# Watch the forecasts (Lemma 4.4)

Fix a position `S` of set `i`. Each point of `S` has a forecast: the probability that it will still be free when set `i` has its
turn. The product of the forecasts starts at the probability that loose points would fit, and it ends at one if `S` is free and
at zero otherwise. A single forecast does not drift, so the product drifts only by the gain from repeats and the loss from pairs.
-/
noncomputable section
open Finset Matrix

namespace MirrorTheory.Greedy
variable {Ω : Type} [DecidableEq Ω] (P : Greedy Ω) {i j : ℕ} {U B S : Finset Ω} {x : Ω}

/-- The probability that `x` is free before step `i`, if `U` is covered before step `j`. -/
def forecast (i j : ℕ) (U : Finset Ω) (x : Ω) : ℝ := (P.run j U i).pr (x ∉ ·)

/-- The mean, before step `j`, of the product of the forecasts for the points of `S`. -/
def meanProduct (i j : ℕ) (S : Finset Ω) : ℝ := (P.covered j).ex fun U => ∏ x ∈ S, P.forecast i j U x

/-- The product of the first forecasts: the probability that set `i` would fit if its points were independent. -/
def b (i : ℕ) : ℝ := (P.μ i).ex fun S => ∏ x ∈ S, (P.covered i).pr (x ∉ ·)

theorem forecast_mem (i j : ℕ) (U : Finset Ω) (x : Ω) : P.forecast i j U x ∈ Set.Icc 0 1 :=
  ⟨Law.pr_nonneg _ _, Law.pr_le_one _ _⟩

theorem forecast_of_mem (hx : x ∈ U) : P.forecast i j U x = 0 := by
  refine Law.pr_eq_zero_iff.2 ?_
  induction i with
  | zero => simpa [run] using hx
  | succ i ih =>
    rw [run]
    split_ifs
    · simp only [Law.mem_support_bind, Law.mem_support_map, not_not] at ih ⊢
      rintro _ ⟨U', hU', B, -, rfl⟩
      exact mem_union_left _ (ih U' hU')
    · simpa using hx

/-- Each forecast is a martingale, so the linear part of the change has mean zero. -/
theorem ex_linearPart (hj : j < i) (S U : Finset Ω) :
    ((P.draw j U).ex fun B => linearPart S (P.forecast i j U) (P.forecast i (j + 1) (U ∪ B))) = 0 := by
  simp only [linearPart, Law.ex_sum, Law.ex_mul_const, Law.ex_sub, Law.ex_const]
  exact sum_eq_zero fun y _ => by simp only [forecast, P.run_eq_bind hj, Law.pr_bind, sub_self, zero_mul]

/-- Most of the gain from repeats is collected, since the position `B` is usually free and the product is usually near one. -/
theorem gain_ge (hi : i ≤ P.k) (hj : j < i) (hS : S ∈ (P.μ i).support) :
    13 / 15 * (P.μ j).ex (fun B => (#(S ∩ B) - 1 : ℕ)) ≤
      (P.covered j).ex fun U => (P.draw j U).ex fun B => (#(S ∩ B) - 1 : ℕ) * ∏ x ∈ S, P.forecast i j U x := by
  have product_nonneg (U) : 0 ≤ ∏ x ∈ S, P.forecast i j U x := prod_nonneg fun x _ => (P.forecast_mem i j U x).1
  have union_bound (B U : Finset Ω) : 1 - ∑ x ∈ B, ind U x - ∑ x ∈ S, (P.run j U i).pr (x ∈ ·) ≤
      if Disjoint B U then ∏ x ∈ S, P.forecast i j U x else 0 := by
    split_ifs with h
    · simp only [forecast, Law.pr_not]
      linarith [sum_nonneg fun x (_ : x ∈ B) => ind_nonneg U x, Real.one_sub_sum_le_prod_one_sub S
        (fun x _ => (P.run j U i).pr_nonneg (x ∈ ·)) fun x _ => Law.pr_le_one _ _]
    · obtain ⟨a, haB, haU⟩ := not_disjoint_iff.1 h
      have := single_le_sum (fun x _ => ind_nonneg U x) haB
      rw [ind_apply, ite_eq_left haU] at this
      linarith [sum_nonneg fun x (_ : x ∈ S) => (P.run j U i).pr_nonneg (x ∈ ·)]
  have usually (B) (hB : B ∈ (P.μ j).support) :
      13 / 15 ≤ (P.covered j).ex fun U => if Disjoint B U then ∏ x ∈ S, P.forecast i j U x else 0 := by
    refine le_trans ?_ (Law.ex_mono _ (union_bound B))
    simp only [Law.ex_sub, Law.ex_const, Law.ex_sum, ind_apply, ← Law.pr_eq, ← Law.pr_bind, P.covered_bind_run hj.le]
    linarith [P.sum_pr_mem_covered_le hi hS, P.sum_pr_mem_covered_le (by omega) hB]
  refine le_trans ?_ (Law.ex_mono _ fun U => P.le_ex_draw j U fun B => mul_nonneg (Nat.cast_nonneg _) (product_nonneg U))
  rw [Law.ex_comm, mul_comm, ← Law.ex_mul_const]
  refine Law.ex_mono_support _ fun B hB => (mul_le_mul_of_nonneg_left (usually B hB) (Nat.cast_nonneg _)).trans_eq ?_
  simp only [← Law.ex_const_mul, mul_ite, mul_zero]

variable [Fintype Ω]

/-- The mean effect of set `j` on the forecast for a point. -/
def v (j : ℕ) : Ω → ℝ := (1 + P.Γ j) *ᵥ P.u j

/-- How far the forecasts outside `B` can move when set `j` lands on `B`. -/
def ζ (j : ℕ) (B : Finset Ω) : Ω → ℝ := P.Γ j *ᵥ ind B + θ • P.v j

theorem ζ_nonneg (j : ℕ) (B : Finset Ω) (x : Ω) : 0 ≤ P.ζ j B x :=
  add_nonneg ((P.lineSums_Γ j).mulVec_nonneg (ind_nonneg B) x)
    (mul_nonneg (by norm_num) ((P.lineSums_one_add_Γ j).mulVec_nonneg (P.u_nonneg j) x))

theorem forecast_near (hi : i ≤ P.k) (hj : j < i) (hU : #U ≤ P.σ j) (hB : B ∈ (P.draw j U).support) (hx : x ∉ B) :
    |P.forecast i (j + 1) (U ∪ B) x - P.forecast i j U x| ≤ P.ζ j B x := by
  have now : Lipschitz (P.σ i) (ind {x}) fun U => if x ∉ U then 1 else 0 := ⟨ind_nonneg _, fun U y _ => by
    by_cases h : x ∈ U <;> by_cases e : x = y <;> simp_all [ind_apply, eq_comm]⟩
  have row : ind {x} ᵥ* (1 + P.Γ j) = (1 + P.Γ j) x := by ext y; simp [vecMul, dotProduct, ind_apply]
  have ahead := P.lipschitz_run now (hi.trans P.k.le_succ) hj
  simp only [row, ← Law.pr_eq] at ahead
  have after := P.abs_union_draw_sub_le ahead (by omega) hU hB
  have before := P.abs_ex_draw_sub_le ahead (by omega) hU
  rw [← Law.pr_bind, ← P.run_eq_bind hj, abs_sub_comm] at before
  refine ((abs_sub_le _ _ _).trans (add_le_add after before)).trans_eq (congrArg (· + _) ?_)
  simp [mulVec, dotProduct, ind_apply, sum_add_distrib, Matrix.one_apply, hx]

/-- The loss that step `j` causes for set `i`. It counts triangles and longer cycles of sets. -/
def loss (i j : ℕ) : ℝ := (P.μ i).ex fun S => (P.μ j).ex fun B => pairLoss S B (P.ζ j B)

theorem loss_nonneg (i j : ℕ) : 0 ≤ P.loss i j :=
  Law.ex_nonneg _ _ fun S => Law.ex_nonneg _ _ fun B => pairLoss_nonneg S B (P.ζ_nonneg j B)

/-- The drift of the product in one step. -/
theorem meanProduct_step (hi : i ≤ P.k) (hj : j < i) (hS : S ∈ (P.μ i).support) :
    P.meanProduct i j S + 13 / 15 * (P.μ j).ex (fun B => (#(S ∩ B) - 1 : ℕ)) - θ * (P.μ j).ex (fun B => pairLoss S B (P.ζ j B))
      ≤ P.meanProduct i (j + 1) S := by
  have hjk : j ≤ P.k := by omega
  have drift := (P.covered j).ex_mono_support fun U hU => (P.draw j U).ex_mono_support fun B hB =>
    prod_drift (P.forecast_mem i j U) (P.forecast_mem i (j + 1) (U ∪ B)) (P.ζ_nonneg j B) S B
      (fun x hx => P.forecast_of_mem (mem_union_right U hx)) fun x => P.forecast_near hi hj (P.card_covered hjk hU) hB
  simp only [Law.ex_sub, Law.ex_add, Law.ex_const, P.ex_linearPart hj] at drift
  have loss := (P.covered j).ex_le_const_support fun U hU =>
    P.ex_draw_le hjk (P.card_covered hjk hU) fun B => pairLoss_nonneg S B (P.ζ_nonneg j B)
  simp only [meanProduct, covered_succ, Law.ex_bind, Law.ex_map]
  linarith [P.gain_ge hi hj hS]

/-- **Lemma 4.4.** Set `i` fits as often as loose points would, plus its gains, less its losses. -/
theorem forecasts (hi : i ≤ P.k) :
    P.b i + 13 / 15 * ∑ j ∈ range i, P.repeats i j - θ * ∑ j ∈ range i, P.loss i j ≤ (P.covered i).ex (P.free i) := by
  have start : (P.μ i).ex (P.meanProduct i 0) = P.b i := rfl
  have finish : (P.μ i).ex (P.meanProduct i i) = (P.covered i).ex (P.free i) := by
    refine (Law.ex_comm _ _ _).trans (Law.ex_congr _ fun U => ?_)
    simp only [forecast, run_self, free, Law.pr_eq, Law.ex_pure, prod_boole, Finset.disjoint_left]
    exact Law.ex_congr _ fun S => by congr
  have so_far (t : ℕ) (ht : t ≤ i) :
      P.b i + 13 / 15 * ∑ j ∈ range t, P.repeats i j - θ * ∑ j ∈ range t, P.loss i j ≤ (P.μ i).ex (P.meanProduct i t) := by
    induction t with
    | zero => simp [start]
    | succ t ih =>
      have step := (P.μ i).ex_mono_support fun S hS => P.meanProduct_step hi ht hS
      rw [Law.ex_sub, Law.ex_add, Law.ex_const_mul, Law.ex_const_mul, ← repeats, ← loss] at step
      rw [sum_range_succ, sum_range_succ]
      linarith [ih (by omega)]
  exact finish ▸ so_far i le_rfl

end MirrorTheory.Greedy
