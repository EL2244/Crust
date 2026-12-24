import MinimumBisection.Graphs.Gadget

/-!
# The gadgets count violations (inequality (8.1))

Give every equation its gadget. Because the pairs mix, the charge for separated pairs is nearly the same under all balanced
assignments. Up to that error, the total cost is a constant plus half the number of violated equations.
-/

noncomputable section

namespace MinimumBisection

open Complexity Constants Finset

variable {U J : Type} [Fintype J] (eqn : J → Σ n, Equation n U)

/-- The total cost `Ψ` of the gadgets of the equations `eqn j`. -/
def totalCost (A : U → ZMod 2) : ℕ := ∑ j, gadgetCost (eqn j).1 (eqn j).2.rhs (ones A (eqn j).2)

/-- The mean `c̄` of the constants of the gadgets. -/
def meanConstant : ℚ := (∑ j, gadgetConstant (eqn j).1 (eqn j).2.rhs) / Fintype.card J

/-- A bound on the cost per equation of the honest assignment. The reductions compute their thresholds from it. -/
def honestCost : ℚ := meanConstant eqn + (α / 2 + g / 8)

theorem btime_honestCost {I : Type} {e : I → Tree} {U J : I → Type} [∀ a, Coded (U a)] [∀ a, Coded (J a)]
    [∀ a, Fintype (J a)] {eqn : ∀ a, J a → Σ n, Equation n (U a)} (h : PTime e eqn) :
    BTime e fun a => honestCost (eqn a) := by
  have := h.listed
  polytime

variable [Nonempty J]

theorem meanConstant_cast : (meanConstant eqn : ℝ) = (law eqn).ex fun E => gadgetConstant E.1 E.2.rhs := by
  simp [meanConstant, ex_unif]

omit [Nonempty J] in
theorem honestCost_cast : (honestCost eqn : ℝ) = meanConstant eqn + (α / 2 + g / 8) := by simp [honestCost]

namespace Encodes

variable [Fintype U] {eqn} {satisfiable : Prop} (h : Encodes (g / 2) (law eqn) satisfiable)
include h

theorem arity_eqn (j : J) : Even (eqn j).1 ∧ 2 ≤ (eqn j).1 ∧ (eqn j).1 ≤ k := h.arity _ (mem_support_law.2 ⟨j, rfl⟩)

theorem nonempty : Nonempty U :=
  ‹Nonempty J›.elim fun j => ⟨(eqn j).2.var ⟨1, (h.arity_eqn j).2.1⟩⟩

/-- **Inequality (8.1),** with the saving of order `μ²` that an unbalanced assignment can make. -/
theorem totalCost_bounds (A : U → ZMod 2) : ∃ error : ℝ, -(g / 8 + k ^ 2 * mean A ^ 2 / 8) ≤ error ∧ error ≤ g / 8 ∧
    totalCost eqn A = Fintype.card J * (meanConstant eqn + violated (law eqn) A / 2 + error) := by
  classical
  have mix := abs_le.1 (h.mix A)
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, Law.ex_sub, Law.ex_mul_const] at mix
  have few : ((law eqn).ex fun E => #(pairs E.1)) ≤ k ^ 2 / 2 :=
    Law.ex_le_const_support _ fun E hE => card_pairs_le (h.arity E hE).2.2
  have nonneg : 0 ≤ (law eqn).ex fun E => #(pairs E.1) := Law.ex_nonneg _ _ fun _ => Nat.cast_nonneg _
  refine ⟨-((law eqn).ex fun E => ∑ p ∈ pairs E.1, bitSign (A (E.2.var p.1) + A (E.2.var p.2))) / 4,
    by linarith [mix.2, mul_le_mul_of_nonneg_right few (sq_nonneg (mean A))],
    by linarith [mix.1, mul_nonneg nonneg (sq_nonneg (mean A))], ?_⟩
  rw [totalCost, Nat.cast_sum, sum_eq_card_mul_ex_unif,
    Law.ex_congr _ fun j => gadgetCost_ones (h.arity_eqn j).1 A (eqn j).2, meanConstant_cast, violated, Law.pr_eq]
  simp only [ex_law, Law.ex_add, Law.ex_sub, Law.ex_div_const]
  ring

/-- If the circuit is satisfiable, some balanced assignment is cheap. -/
theorem exists_cheap (sat : satisfiable) : ∃ A, Balanced A ∧ (totalCost eqn A : ℝ) ≤ Fintype.card J * honestCost eqn := by
  obtain ⟨A, balanced, good⟩ := h.complete sat
  obtain ⟨error, -, small, eq⟩ := h.totalCost_bounds A
  exact ⟨A, balanced, eq.trans_le (mul_le_mul_of_nonneg_left (by linarith [honestCost_cast eqn]) (Nat.cast_nonneg _))⟩

/-- If not, every assignment costs `g / 4` more per equation, less the saving from its imbalance. -/
theorem expensive (unsat : ¬satisfiable) (A : U → ZMod 2) :
    Fintype.card J * (honestCost eqn + g / 4 - k ^ 2 * mean A ^ 2 / 8) ≤ totalCost eqn A := by
  obtain ⟨error, large, -, eq⟩ := h.totalCost_bounds A
  exact eq ▸ mul_le_mul_of_nonneg_left (by linarith [honestCost_cast eqn, h.sound unsat A]) (Nat.cast_nonneg _)

theorem honestCost_nonneg : (0 : ℝ) ≤ honestCost eqn := by
  have : (0 : ℝ) ≤ meanConstant eqn :=
    meanConstant_cast eqn ▸ Law.const_le_ex_support _ fun E hE => gadgetConstant_nonneg (h.arity E hE).2.1 _
  linarith [honestCost_cast eqn, α_eq, g_eq]

theorem honestCost_lt : (honestCost eqn : ℝ) < 2 ^ 24 := by
  have : (meanConstant eqn : ℝ) ≤ ((k / 2 + 1) * k : ℕ) := meanConstant_cast eqn ▸ Law.ex_le_const_support _ fun E hE =>
    have ⟨even, _, short⟩ := h.arity E hE
    (gadgetConstant_le even _).trans (Nat.cast_le.2 (Nat.mul_le_mul (by omega) short))
  norm_num [k] at this
  linarith [honestCost_cast eqn, α_eq, g_eq]

end Encodes

end MinimumBisection
