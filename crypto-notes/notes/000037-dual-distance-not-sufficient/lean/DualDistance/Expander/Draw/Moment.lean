import DualDistance.Expander.Draw.Model
import Shared.Probability.Concentration.Jensen

/-!
# A given set is unlikely to be bad

Step 2 of Lemma 6.3. The scores of the equations are independent, and we bound their exponential moment. An equation
scores only if two of its choices fall into `U`, which is a walk of two steps that starts and ends at the hubs of `U`.
This is where the graph has to contract small sets.
-/

noncomputable section
namespace DualDistance.SiteGraph
open Finset Real

variable {Q k κ ℓ : ℕ} {Γ : SiteGraph Q} {ρ : ℝ} (U : Finset (Γ.Variable k ℓ))

/-! ## One equation -/

/-- The factor that a variable brings to the exponential of a score, if it has to lie in `U` and pays the share `θ` of
its cost. -/
def gain (θ : ℝ) (x : Γ.Variable k ℓ) : ℝ := if x ∈ U then exp (θ * cost U x) else 0

/-- The factor for the place `l` of an equation whose cheapest variable from `U` is in the place `i`, and which has
another in the place `j`. -/
def placeFactor (i j l : Fin k) (c : Γ.Hub × Fin ℓ) : ℝ :=
  if l = i then gain U (3 / 8) (chosen l c) else if l = j then gain U (5 / 8) (chosen l c)
  else 1 + gain U (5 / 8) (chosen l c)

theorem placeFactor_nonneg (i j l : Fin k) (c : Γ.Hub × Fin ℓ) : 0 ≤ placeFactor U i j l c := by
  unfold placeFactor gain
  split_ifs <;> positivity

/-- A nonzero score needs two places: that of the cheapest variable from `U`, and that of another. -/
theorem exp_score_le (c : Fin k → Γ.Hub × Fin ℓ) :
    exp (score (cost U) (chosenVars c ∩ U)) ≤ 1 + ∑ p ∈ univ.offDiag, ∏ l, placeFactor U p.1 p.2 l (c l) := by
  have nonneg (p) (_ : p ∈ (univ : Finset (Fin k)).offDiag) : 0 ≤ ∏ l, placeFactor U p.1 p.2 l (c l) :=
    prod_nonneg fun l _ => placeFactor_nonneg ..
  by_cases large : 2 ≤ #(chosenVars c ∩ U)
  swap
  · simpa [score, jointCost, leastCost, large] using sum_nonneg nonneg
  obtain ⟨x, hx, least⟩ := (chosenVars c ∩ U).exists_mem_eq_inf' (card_pos.1 (by omega)) (cost U)
  obtain ⟨y, hy, ne⟩ := exists_mem_ne large x
  rw [mem_inter, mem_chosenVars] at hx hy
  obtain ⟨⟨i, rfl⟩, hi⟩ := hx
  obtain ⟨⟨j, rfl⟩, hj⟩ := hy
  refine le_add_of_nonneg_of_le zero_le_one (le_trans ?_ (single_le_sum nonneg (a := (i, j)) (by simp; grind)))
  have by_places : score (cost U) (chosenVars c ∩ U) =
      ∑ l, (5 / 8 * (if chosen l (c l) ∈ U then cost U (chosen l (c l)) else 0) -
        1 / 4 * if l = i then cost U (chosen l (c l)) else 0) := by
    rw [score, jointCost, leastCost, ite_eq_left large, dite_eq_left large, least, sum_sub_distrib, ← mul_sum, ← mul_sum,
      sum_ite_eq', ite_eq_left (mem_univ i), ← sum_ite_mem, chosenVars, sum_map]
    rfl
  rw [by_places, exp_sum]
  refine prod_le_prod₀ (fun _ _ => (exp_pos _).le) fun l _ => ?_
  by_cases first : l = i
  · simp only [placeFactor, gain, first, hi, ite_true]
    exact exp_le_exp.2 (by linarith)
  · simp only [placeFactor, gain, ite_eq_right first]
    split_ifs <;> simp_all

variable [NeZero Q] [NeZero ℓ]

/-- A choice from a pool falls into `U` with probability `f`, and then gains `(e⁴ / f) ^ θ`. -/
theorem ex_gain (g : Γ.Site) (i : Fin k) {θ : ℝ} (hθ : θ < 1) :
    (Γ.pick ℓ g).ex (fun c => gain U θ (chosen i c)) =
      exp (4 * θ) * (Γ.neighbour g).ex fun v => fraction U (i, v) ^ (1 - θ) := by
  rw [pick, Law.ex_prod, ← Law.ex_const_mul]
  refine Law.ex_congr _ fun v => ?_
  calc (unif (Fin ℓ)).ex (fun j => gain U θ (chosen i (v, j)))
      = (∑ _j ∈ members U (i, v), exp (θ * (4 - log (fraction U (i, v))))) / ℓ := by
        rw [ex_unif, Fintype.card_fin, members, sum_filter]; rfl
    _ = fraction U (i, v) * exp (θ * (4 - log (fraction U (i, v)))) := by
        rw [sum_const, nsmul_eq_mul, mul_div_right_comm]; rfl
    _ = exp (4 * θ) * fraction U (i, v) ^ (1 - θ) := by
        rcases (fraction_nonneg U (i, v)).eq_or_lt with zero | pos
        · rw [← zero, zero_rpow (by linarith), zero_mul, mul_zero]
        · rw [rpow_def_of_pos pos, ← exp_add, show 4 * θ + log (fraction U (i, v)) * (1 - θ) =
            log (fraction U (i, v)) + θ * (4 - log (fraction U (i, v))) by ring, exp_add, exp_log pos]

/-- The two special places contribute the means of `f ^ (5/8)` and `f ^ (3/8)`, and every place a constant. -/
theorem ex_placeFactor_le (g : Γ.Site) {i j : Fin k} (ne : i ≠ j) (l : Fin k) :
    (Γ.pick ℓ g).ex (placeFactor U i j l) ≤ exp 4 *
      ((if l = i then (Γ.neighbour g).ex fun v => fraction U (l, v) ^ (5 / 8 : ℝ) else 1) *
        if l = j then (Γ.neighbour g).ex fun v => fraction U (l, v) ^ (3 / 8 : ℝ) else 1) := by
  have nonneg (a : ℝ) : 0 ≤ (Γ.neighbour g).ex fun v => fraction U (l, v) ^ a :=
    Law.ex_nonneg _ _ fun v => rpow_nonneg (fraction_nonneg ..) a
  have cheapest := ex_gain U g l (θ := 3 / 8) (by norm_num)
  have other := ex_gain U g l (θ := 5 / 8) (by norm_num)
  norm_num at cheapest other
  unfold placeFactor
  split_ifs with first second second
  · exact absurd (first.symm.trans second) ne
  · rw [cheapest, mul_one]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.2 (by norm_num)) (nonneg _)
  · rw [other, one_mul]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.2 (by norm_num)) (nonneg _)
  · rw [Law.ex_add, Law.ex_const, other, show (4 : ℝ) = 5 / 2 + 3 / 2 by norm_num, exp_add]
    have le_one : ((Γ.neighbour g).ex fun v => fraction U (l, v) ^ (3 / 8 : ℝ)) ≤ 1 :=
      Law.ex_le_const _ fun v => rpow_le_one (fraction_nonneg ..) (fraction_le_one ..) (by norm_num)
    linarith [add_one_le_exp (5 / 2), mul_le_mul_of_nonneg_left le_one (exp_pos (5 / 2)).le,
      mul_le_mul_of_nonneg_left (add_one_le_exp (3 / 2)) (exp_pos (5 / 2)).le]

/-- The mean of `f(v) ^ (5/8) · f'(v') ^ (3/8)` over two independent neighbours of the site `g`. -/
def pairMean (f f' : Γ.Hub → ℝ) (g : Γ.Site) : ℝ :=
  ((Γ.neighbour g).ex fun v => f v ^ (5 / 8 : ℝ)) * (Γ.neighbour g).ex fun v => f' v ^ (3 / 8 : ℝ)

/-- The exponential moment of the score of one equation at the site `g`. -/
theorem ex_exp_score_le (g : Γ.Site) :
    ((Γ.pick ℓ g).iid (Fin k)).ex (fun c => exp (score (cost U) (chosenVars c ∩ U))) ≤
      1 + exp (4 * k) * ∑ p ∈ univ.offDiag,
        pairMean (fun v => fraction U (p.1, v)) (fun v => fraction U (p.2, v)) g := by
  refine (Law.ex_mono _ (exp_score_le U)).trans ?_
  rw [Law.ex_add, Law.ex_const, Law.ex_sum, mul_sum]
  gcongr with p hp
  rw [Law.ex_pi_prod _ (placeFactor U p.1 p.2)]
  refine (prod_le_prod₀ (fun l _ => Law.ex_nonneg _ _ (placeFactor_nonneg U _ _ l))
    fun l _ => ex_placeFactor_le U g (mem_offDiag.1 hp).2.2 l).trans_eq ?_
  simp only [prod_mul_distrib, prod_ite_eq', mem_univ, ite_true, prod_const, card_univ, Fintype.card_fin, pairMean,
    ← exp_nat_mul, mul_comm (4 : ℝ)]

/-! ## All the equations -/

/-- Hölder's inequality, and then the contraction, applied to the square roots of `f` and `f'`. -/
theorem ContractsSmallSets.sum_pairMean_le (hΓ : Γ.ContractsSmallSets ρ) (hρ : 0 ≤ ρ) {ι : Type} {f : ι → Γ.Hub → ℝ}
    {T : Finset Γ.Hub} {m : ℝ} (small : Q * #T ≤ Γ.size) (support : ∀ i, ∀ v ∉ T, f i v = 0)
    (nonneg : ∀ i v, 0 ≤ f i v) (total : ∀ i, ∑ v, f i v ≤ m) (i j : ι) :
    ∑ g, pairMean (f i) (f j) g ≤ ρ ^ (3 / 4 : ℝ) * m := by
  let root (i g) : ℝ := (Γ.neighbour g).ex fun v => √(f i v)
  have mean_nonneg (g) : 0 ≤ (Γ.neighbour g).ex (f i) := Law.ex_nonneg _ _ (nonneg i)
  have roots_nonneg (g) : 0 ≤ root i g * root j g :=
    mul_nonneg (Law.ex_nonneg _ _ fun _ => sqrt_nonneg _) (Law.ex_nonneg _ _ fun _ => sqrt_nonneg _)
  have hm : 0 ≤ m := (sum_nonneg fun v _ => nonneg i v).trans (total i)
  have contraction (i) : ∑ g, root i g ^ 2 ≤ ρ * m := by
    have := hΓ T (fun v => √(f i v)) small fun v hv => by simp [support i v hv]
    simp only [sq_sqrt (nonneg i _), ← ex_neighbour] at this
    exact this.trans (mul_le_mul_of_nonneg_left (total i) hρ)
  have two_steps : ∑ g, root i g * root j g ≤ ρ * m := by
    have := sum_le_sum (s := univ) fun g _ => two_mul_le_add_sq (root i g) (root j g)
    simp only [mul_assoc, ← mul_sum, sum_add_distrib] at this
    linarith [contraction i, contraction j]
  have at_site (g) :
      pairMean (f i) (f j) g ≤ (Γ.neighbour g).ex (f i) ^ (1 / 4 : ℝ) * (root i g * root j g) ^ (3 / 4 : ℝ) := by
    have holder := ((Γ.neighbour g).prod (Γ.neighbour g)).holder_rpow (p := 1 / 4) (q := 3 / 4)
      (X := fun v => f i v.1) (Y := fun v => √(f i v.1) * √(f j v.2)) (by norm_num) (by norm_num) (by norm_num)
      (fun _ _ => nonneg ..) fun _ _ => by positivity
    have powers (v v') : f i v ^ (1 / 4 : ℝ) * (√(f i v) * √(f j v')) ^ (3 / 4 : ℝ) =
        f i v ^ (5 / 8 : ℝ) * f j v' ^ (3 / 8 : ℝ) := by
      rw [mul_rpow (sqrt_nonneg _) (sqrt_nonneg _), sqrt_eq_rpow, sqrt_eq_rpow, ← rpow_mul (nonneg ..),
        ← rpow_mul (nonneg ..), ← mul_assoc, ← rpow_add' (nonneg ..) (by norm_num)]
      norm_num
    simpa only [powers, Law.ex_prod, Law.ex_const, Law.ex_const_mul, Law.ex_mul_const, pairMean, root] using holder
  calc ∑ g, pairMean (f i) (f j) g
      ≤ (∑ g, (Γ.neighbour g).ex (f i)) ^ (1 / 4 : ℝ) * (∑ g, root i g * root j g) ^ (3 / 4 : ℝ) :=
        (sum_le_sum fun g _ => at_site g).trans <| sum_rpow_mul_rpow_le _ (by norm_num) (by norm_num) (by norm_num)
          (fun g _ => mean_nonneg g) fun g _ => roots_nonneg g
    _ ≤ m ^ (1 / 4 : ℝ) * (ρ * m) ^ (3 / 4 : ℝ) := by
        have := sum_nonneg (s := univ) fun g _ => mean_nonneg g
        have := sum_nonneg (s := univ) fun g _ => roots_nonneg g
        gcongr
        exact (Γ.sum_ex_neighbour _).trans_le (total i)
    _ = ρ ^ (3 / 4 : ℝ) * m := by
        rw [mul_rpow hρ hm, mul_left_comm, ← rpow_add' hm (by norm_num)]
        norm_num

omit [NeZero Q] [NeZero ℓ] in
theorem sum_fraction_le (i : Fin k) : ∑ v, fraction U (i, v) ≤ #U / ℓ :=
  calc ∑ v, fraction U (i, v) ≤ ∑ p, fraction U p := by
        rw [Fintype.sum_prod_type]
        exact single_le_sum (f := fun i => ∑ v, fraction U (i, v))
          (fun _ _ => sum_nonneg fun _ _ => fraction_nonneg ..) (mem_univ i)
    _ = #U / ℓ := by simpa [fraction, div_eq_mul_inv] using (sum_eq_sum_pools U fun _ => (ℓ : ℝ)⁻¹).symm

variable (hΓ : Γ.ContractsSmallSets ρ) (hρ : 0 ≤ ρ) (hκ : κ * k ^ 2 * exp (4 * k) * ρ ^ (3 / 4 : ℝ) ≤ 1)
include hΓ hρ hκ

/-- By (6.2), the exponential moment of the total score is at most `exp |U|`. -/
theorem ex_exp_sum_score_le (small : Q * #U ≤ Γ.size) :
    (Γ.draw k κ ℓ).ex (fun ω => exp (∑ e, score (cost U) (ω.vars e ∩ U))) ≤ exp #U := by
  have pairs := hΓ.sum_pairMean_le hρ (f := fun i v => fraction U (i, v)) (T := U.image (·.1.2))
    ((Nat.mul_le_mul_left Q card_image_le).trans small)
    (fun i v hv => by
      rw [fraction, members, filter_false_of_mem fun j _ hj => hv (mem_image_of_mem (·.1.2) hj)]; simp)
    (fun _ _ => fraction_nonneg ..) (sum_fraction_le U)
  simp only [exp_sum, Outcome.vars]
  rw [draw, Law.ex_pi_prod _ fun _ c => exp (score (cost U) (chosenVars c ∩ U))]
  refine (prod_le_prod₀ (fun _ _ => Law.ex_nonneg _ _ fun _ => (exp_pos _).le)
    fun e _ => (ex_exp_score_le U e.1).trans ((add_comm _ _).trans_le (add_one_le_exp _))).trans ?_
  rw [← exp_sum, exp_le_exp, ← mul_sum, sum_comm]
  have hℓ : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne ℓ)
  generalize #U = u at pairs
  calc _ ≤ exp (4 * k) * ∑ _p : Fin k × Fin k, ∑ _j : Fin (κ * ℓ), ρ ^ (3 / 4 : ℝ) * (u / ℓ) := by
        refine mul_le_mul_of_nonneg_left (le_trans (sum_le_sum fun p _ => ?_) (sum_le_sum_of_subset_of_nonneg
          (subset_univ univ.offDiag) fun _ _ _ => sum_nonneg fun _ _ => by positivity)) (exp_pos _).le
        rw [Fintype.sum_prod_type_right]
        exact sum_le_sum fun _ _ => pairs p.1 p.2
    _ = κ * k ^ 2 * exp (4 * k) * ρ ^ (3 / 4 : ℝ) * u := by simp; field_simp
    _ ≤ u := mul_le_of_le_one_left (Nat.cast_nonneg u) hκ

/-- **Step 2.** The probability that `U` is bad falls exponentially with its cost. -/
theorem pr_bad_le {ε : ℝ} (hε : 0 < ε) :
    (Γ.draw k κ ℓ).pr (·.Bad ε U) ≤ exp (#U - (1 + ε / 4) * ∑ x ∈ U, cost U x) := by
  by_cases small : Q * #U ≤ Γ.size
  swap
  · exact (Law.pr_eq_zero _ fun _ bad => small bad.1).trans_le (exp_pos _).le
  calc (Γ.draw k κ ℓ).pr (·.Bad ε U)
      ≤ (Γ.draw k κ ℓ).pr fun ω => exp ((1 + ε / 4) * ∑ x ∈ U, cost U x) ≤ exp (∑ e, score (cost U) (ω.vars e ∩ U)) :=
        Law.pr_mono _ fun ω bad => exp_le_exp.2 (bad.2.le_sum_score (fun x _ => cost_nonneg U x) hε)
    _ ≤ _ := Law.pr_ge_le _ (fun _ => (exp_pos _).le) (exp_pos _)
    _ ≤ _ := by rw [exp_sub]; gcongr; exact ex_exp_sum_score_le U hΓ hρ hκ small

end DualDistance.SiteGraph
