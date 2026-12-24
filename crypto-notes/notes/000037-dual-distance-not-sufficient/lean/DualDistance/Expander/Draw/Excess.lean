import Mathlib

/-!
# What a bad set forces

Step 1 of Lemma 6.3. The *excess* of a set of variables counts how often they meet in an equation. Take a minimal set
whose excess is too large, and give its members any nonnegative costs. Then the equations pay for these costs more than
once, even if each pays only `3/8` of the cost of its cheapest variable in the set and `5/8` of the cost of the others.
-/

noncomputable section
namespace DualDistance
open Finset

variable {E V : Type} [Fintype E] [DecidableEq V]

/-- The *excess* of `U`: each equation contributes all but one of its variables in `U`. -/
def excess (vars : E → Finset V) (U : Finset V) : ℕ := ∑ e, (#(vars e ∩ U) - 1)

/-- `U` is a minimal set whose excess is more than `1 + ε` times its size. -/
def Critical (vars : E → Finset V) (ε : ℝ) (U : Finset V) : Prop :=
  Minimal (fun W : Finset V => (1 + ε) * #W < excess vars W) U

variable {vars : E → Finset V} {ε : ℝ} {U : Finset V} {x y : V}

theorem Critical.lt_excess (h : Critical vars ε U) : (1 + ε) * #U < excess vars U := h.prop

theorem Critical.minimal (h : Critical vars ε U) : ∀ W ⊂ U, excess vars W ≤ (1 + ε) * #W :=
  fun _ smaller => not_lt.1 (h.not_prop_of_lt smaller)

theorem Critical.nonempty (h : Critical vars ε U) : U.Nonempty := by
  rw [nonempty_iff_ne_empty]
  rintro rfl
  simpa [excess] using h.lt_excess

/-- If we keep only equations that avoid the critical subsets of `U`, then the excess of `U` is small. -/
theorem excess_le_of_avoid (hε : 0 ≤ ε) {K : Finset E}
    (avoid : ∀ W ⊆ U, Critical vars ε W → ∀ e ∈ K, ∀ x ∈ vars e, x ∉ W) :
    excess (fun e : K => vars e) U ≤ (1 + ε) * #U := by
  by_contra! large
  let used : Finset V := U ∩ K.biUnion vars
  have excess_le : excess (fun e : K => vars e) U ≤ excess vars used :=
    calc excess (fun e : K => vars e) U = ∑ e ∈ K, (#(vars e ∩ used) - 1) := by
          rw [← sum_coe_sort K]
          refine sum_congr rfl fun e _ => ?_
          rw [← inter_assoc, inter_eq_left.2 (inter_subset_left.trans (subset_biUnion_of_mem vars e.2))]
      _ ≤ excess vars used := sum_le_sum_of_subset (subset_univ K)
  obtain ⟨W, hW, critical⟩ : ∃ W ⊆ used, Critical vars ε W := exists_minimal_le_of_wellFoundedLT _ used <|
    calc (1 + ε) * #used ≤ (1 + ε) * #U := by gcongr; exact inter_subset_left
      _ < excess vars used := large.trans_le (Nat.cast_le.2 excess_le)
  obtain ⟨x, hx⟩ := critical.nonempty
  obtain ⟨e, he, hxe⟩ := mem_biUnion.1 (mem_inter.1 (hW hx)).2
  exact avoid W (hW.trans inter_subset_left) critical e he x hxe hx

/-! ## Consequences of minimality -/

namespace Critical
variable (h : Critical vars ε U) (p : V → Prop) [DecidablePred p]
include h

/-- Removing the variables with the property `p` lowers the excess by at least `1 + ε` for each of them. -/
theorem le_drop : (1 + ε) * #{x ∈ U | p x} + excess vars {x ∈ U | ¬ p x} ≤ excess vars U := by
  have split : (#{x ∈ U | p x} + #{x ∈ U | ¬ p x} : ℝ) = #U := by exact_mod_cast card_filter_add_card_filter_not p
  rcases (filter_subset (¬ p ·) U).eq_or_ssubset with same | smaller
  · rw [same] at split ⊢
    linear_combination (1 + ε) * split
  · linear_combination h.minimal _ smaller + h.lt_excess + (1 + ε) * split

/-- A critical set is connected: however it is cut in two, some equation has variables on both sides. -/
theorem exists_crossing (hx : x ∈ U) (hy : y ∈ U) (px : p x) (py : ¬ p y) :
    ∃ e, ∃ x ∈ vars e ∩ U, ∃ y ∈ vars e ∩ U, p x ∧ ¬ p y := by
  by_contra! uncut
  have additive : excess vars U ≤ excess vars {x ∈ U | p x} + excess vars {x ∈ U | ¬ p x} := by
    simp only [excess, ← sum_add_distrib, inter_filter]
    refine sum_le_sum fun e _ => ?_
    by_cases! meets : ∃ x ∈ vars e ∩ U, p x
    · obtain ⟨x, hx, px⟩ := meets
      rw [filter_true_of_mem fun y hy => uncut e x hx y hy px]
      exact Nat.le_add_right _ _
    · rw [filter_true_of_mem meets]
      exact Nat.le_add_left _ _
  replace additive := (Nat.cast_le (α := ℝ)).2 additive
  rw [Nat.cast_add] at additive
  have split : (#{x ∈ U | p x} + #{x ∈ U | ¬ p x} : ℝ) = #U := by exact_mod_cast card_filter_add_card_filter_not p
  have first := h.minimal {x ∈ U | p x} (filter_ssubset.2 ⟨y, hy, py⟩)
  have second := h.minimal {x ∈ U | ¬ p x} (filter_ssubset.2 ⟨x, hx, not_not.2 px⟩)
  exact h.lt_excess.not_ge (by linear_combination additive + first + second + (1 + ε) * split)

/-- Every variable of a critical set shares at least two equations with the others. -/
theorem two_le_card (hε : 0 < ε) (hx : x ∈ U) : 2 ≤ #{e | x ∈ vars e ∩ U ∧ 2 ≤ #(vars e ∩ U)} := by
  have loss : excess vars U ≤ excess vars (U.erase x) + #{e | x ∈ vars e ∩ U ∧ 2 ≤ #(vars e ∩ U)} := by
    simp only [excess, card_filter, ← sum_add_distrib, inter_erase, card_erase_eq_ite]
    exact sum_le_sum fun e _ => by grind
  have drop := h.le_drop (· = x)
  rw [filter_eq', ite_eq_left hx, card_singleton, filter_ne'] at drop
  replace loss := (Nat.cast_le (α := ℝ)).2 loss
  push_cast at drop loss
  exact (Nat.one_lt_cast (α := ℝ)).1 (by linarith)

end Critical

/-! ## Costs -/

open MeasureTheory in
/-- Integrating over thresholds: if, for every `t`, the sum of `a` over the members of cost above `t` is nonnegative,
then so is its sum weighted by cost. -/
theorem sum_mul_nonneg_of_thresholds {V : Type} {U : Finset V} {a cost : V → ℝ} (nonneg : ∀ x ∈ U, 0 ≤ cost x)
    (above : ∀ t, 0 ≤ ∑ x ∈ U with t < cost x, a x) : 0 ≤ ∑ x ∈ U, a x * cost x :=
  calc 0 ≤ ∫ t, ∑ x ∈ U, (Set.Ico 0 (cost x)).indicator (fun _ => a x) t := integral_nonneg fun t => by
        by_cases ht : 0 ≤ t
        · simpa [Set.indicator_apply, ht, sum_filter] using above t
        · simp [ht]
    _ = ∑ x ∈ U, a x * cost x := by
        rw [integral_finsetSum _ fun x _ => (integrable_indicator_iff measurableSet_Ico).2 (by simp)]
        exact sum_congr rfl fun x hx => by simp [nonneg x hx, mul_comm]

/-- Summing costs over subsets of `U` counts each variable as often as it occurs. -/
theorem sum_sum_eq_sum_card_mul {s : E → Finset V} (hs : ∀ e, s e ⊆ U) (cost : V → ℝ) :
    ∑ e, ∑ x ∈ s e, cost x = ∑ x ∈ U, #{e | x ∈ s e} * cost x := by
  rw [sum_comm' (t' := U) (s' := fun x => {e | x ∈ s e}) fun e x => by simpa using fun hx => hs e hx]
  simp

variable (cost : V → ℝ)

/-- The paper's `cₑ`: the total cost of a set of at least two variables. -/
def jointCost (s : Finset V) : ℝ := if 2 ≤ #s then ∑ x ∈ s, cost x else 0

/-- The paper's `lₑ`: the least cost in a set of at least two variables. -/
def leastCost (s : Finset V) : ℝ := if h : 2 ≤ #s then s.inf' (card_pos.1 (by omega)) cost else 0

/-- The paper's `Zₑ`, for an equation whose variables in `U` are `s`. -/
def score (s : Finset V) : ℝ := 5 / 8 * jointCost cost s - 1 / 4 * leastCost cost s

/-- Let `rest` be the variables of an equation other than the cheapest. Removing the variables of cost above `t` lowers
its excess by at most the number of them in `rest`. -/
theorem exists_rest (s : Finset V) : ∃ rest ⊆ s, jointCost cost s - leastCost cost s = ∑ x ∈ rest, cost x ∧
    ∀ t, #s - 1 ≤ #{x ∈ rest | t < cost x} + (#{x ∈ s | ¬ t < cost x} - 1) := by
  by_cases large : 2 ≤ #s
  swap
  · exact ⟨∅, empty_subset s, by simp [jointCost, leastCost, large], fun t => by omega⟩
  obtain ⟨z, hz, least⟩ := s.exists_mem_eq_inf' (card_pos.1 (by omega)) cost
  refine ⟨s.erase z, erase_subset z s, ?_, fun t => ?_⟩
  · rw [jointCost, leastCost, ite_eq_left large, dite_eq_left large, least, sum_erase_eq_sub hz]
  by_cases ht : t < cost z
  · rw [filter_true_of_mem fun x hx => ht.trans_le (least ▸ inf'_le cost (mem_of_mem_erase hx)), card_erase_of_mem hz]
    exact Nat.le_add_right _ _
  · have := card_filter_add_card_filter_not (s := s) (t < cost ·)
    rw [filter_erase, erase_eq_of_notMem (by simp [ht])]
    omega

namespace Critical
variable {cost} (h : Critical vars ε U) (nonneg : ∀ x ∈ U, 0 ≤ cost x)
include h nonneg

/-- Every variable of `U` is counted in at least two equations. -/
theorem le_sum_jointCost (hε : 0 < ε) : 2 * ∑ x ∈ U, cost x ≤ ∑ e, jointCost cost (vars e ∩ U) := by
  have as_sum (s : Finset V) : jointCost cost s = ∑ x ∈ s with 2 ≤ #s, cost x := by
    unfold jointCost
    split_ifs <;> simp [*]
  simp only [as_sum]
  rw [sum_sum_eq_sum_card_mul (U := U) fun e => (filter_subset _ _).trans inter_subset_right, mul_sum]
  refine sum_le_sum fun x hx => mul_le_mul_of_nonneg_right ?_ (nonneg x hx)
  simp only [mem_filter]
  exact_mod_cast h.two_le_card hε hx

/-- Even without their cheapest variables, the equations pay `1 + ε` times the total cost. -/
theorem le_sum_sub_leastCost :
    (1 + ε) * ∑ x ∈ U, cost x ≤ ∑ e, (jointCost cost (vars e ∩ U) - leastCost cost (vars e ∩ U)) := by
  choose rest subset sum_rest loss using fun e => exists_rest cost (vars e ∩ U)
  have count := sum_sum_eq_sum_card_mul (U := U) fun e => (subset e).trans inter_subset_right
  simp only [sum_rest]
  rw [count, mul_sum, ← sub_nonneg, ← sum_sub_distrib]
  simp only [← sub_mul]
  refine sum_mul_nonneg_of_thresholds nonneg fun t => ?_
  have total_loss :
      (excess vars U : ℝ) ≤ ∑ e, (#{x ∈ rest e | t < cost x} : ℝ) + excess vars {x ∈ U | ¬ t < cost x} := by
    norm_cast
    simp only [excess, ← sum_add_distrib, inter_filter]
    exact sum_le_sum fun e _ => loss e t
  have counted := count fun x => if t < cost x then 1 else 0
  simp only [sum_boole, mul_ite, mul_one, mul_zero] at counted
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, sum_filter]
  linarith [h.le_drop (t < cost ·)]

/-- **Inequality (6.3).** The scores of the equations add up to more than the cost of a critical set. -/
theorem le_sum_score (hε : 0 < ε) : (1 + ε / 4) * ∑ x ∈ U, cost x ≤ ∑ e, score cost (vars e ∩ U) := by
  have second := h.le_sum_sub_leastCost nonneg
  simp only [score, sum_sub_distrib, ← mul_sum] at second ⊢
  linear_combination 3 / 8 * h.le_sum_jointCost nonneg hε + 1 / 4 * second

end Critical
end DualDistance
