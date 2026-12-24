import GroupDiameter.Statements
import Shared.Probability.Divergence.ChiSquared

/-! # What `a_t` measures

The remarks after Definition 1.2. The main proof does not use them. -/

open Equiv Finset

namespace GroupDiameter

theorem chiSq_unif_eq_zero_iff {X : Type} [Fintype X] [Nonempty X] {ν : Law X} : chiSq ν (unif X) = 0 ↔ ν = unif X := by
  refine ⟨fun h => Law.ext_mass fun x => ?_, fun h => h ▸ chiSq_self ν⟩
  have := (Law.ex_eq_zero_iff _ fun _ => sq_nonneg _).1 h x (mem_support_unif x)
  exact eq_of_div_eq_one (sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 this))

theorem collisions_measure_uniformity : CollisionsMeasureUniformity := by
  intro n t _ μ
  have card_ne : (Fintype.card (Tuple n t) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have each (x : Tuple n t) :
      chiSq (μ.map (· • x)) (unif _) = Fintype.card (Tuple n t) * ∑ y, (μ.pr fun g => g • x = y) ^ 2 - 1 := by
    rw [eq_sub_iff_add_eq', one_add_chiSq_unif, Law.collision, Law.ex_eq_sum_mass]
    simp only [Law.mass_map, sq]
  have excess : collisions t μ - 1 = (unif (Tuple n t)).ex fun x => chiSq (μ.map (· • x)) (unif _) := by
    simp only [each, Law.ex_sub, Law.ex_const, Law.ex_const_mul]
    rw [ex_unif, mul_div_cancel₀ _ card_ne, collisions]
  refine ⟨sub_nonneg.1 (excess ▸ Law.ex_nonneg _ _ fun _ => chiSq_nonneg _ _), ?_, excess⟩
  rw [← sub_eq_zero, excess, Law.ex_eq_zero_iff _ fun _ => chiSq_nonneg _ _]
  simp only [mem_support_unif, true_implies, chiSq_unif_eq_zero_iff]

end GroupDiameter
