import Mod2Mod3.Cubes.Sparse
import Mod2Mod3.Entropy.Gap
import Shared.LinearAlgebra.Estimates

/-! # Making the values at the corners uniform

The gap in entropy was computed for values that are uniform, except that their alternating sum vanishes if the directions
are zero-sum. Here we arrange this for every sparse function. Take a combination of R cubes, corner by corner, and add a
random map with alternating sum zero, which erases everything about the values but their own alternating sum.

The paper simply adds the R cubes. We give them random coefficients, so that the alternating sum is exactly uniform as soon
as one cube has a nonzero sum. -/

noncomputable section
namespace Mod2Mod3
open Complexity Cryptography Finset

variable {n a R r : ℕ} {f : Str n → F3} {z : Fin a → Str n}

/-- Public coins: the coefficients of R cubes, and a value for each corner. -/
abbrev Mask (R a : ℕ) : Type := (Fin R → F3) × (Str a → F3)

/-- The masked value at the corner u, if the R cubes have the values y there. -/
def masked (μ : Mask R a) (y : Fin R → F3) (u : Str a) : F3 := ∑ i, μ.1 i * y i + balance μ.2 u

/-- The masked values at all corners, for cubes that are placed at the points x. The key holder can compute them. -/
def cubeValues (f : Str n → F3) (z : Fin a → Str n) (x : Fin R → Str n) (μ : Mask R a) : Str a → F3 :=
  fun u => masked μ (fun i => f (x i + corner z u)) u

/-- The entry of the pattern at a corner depends only on the values at that corner. -/
theorem pattern_cubeValues (b : F2) (x : Fin R → Str n) (μ : Mask R a) (u : Str a) :
    pattern b (cubeValues f z x μ) u = pattern b (masked μ fun i => f (x i + corner z u)) u := rfl

private theorem altSum_add (φ ψ : Str a → F3) : altSum (φ + ψ) = altSum φ + altSum ψ := by
  simp only [altSum, Pi.add_apply, mul_add, sum_add_distrib]

private theorem altSum_sub (φ ψ : Str a → F3) : altSum (φ - ψ) = altSum φ - altSum ψ := by
  simp only [altSum, Pi.sub_apply, mul_sub, sum_sub_distrib]

private theorem altSum_combination (x : Fin R → Str n) (c : Fin R → F3) :
    (altSum fun u => ∑ i, c i * f (x i + corner z u)) = ∑ i, c i * cubeSum f z (x i) := by
  simp only [cubeSum, altSum, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun u _ => by ring

/-- For zero-sum directions the values are uniform among those with alternating sum zero. -/
theorem law_cubeValues_of_zeroSum (zero : ZeroSum f z) (x : Fin R → Str n) :
    law (cubeValues f z x) = law (balance (a := a)) := by
  refine law_prod_const fun c => ?_
  rw [← law_comp (law_add_left fun u => ∑ i, c i * f (x i + corner z u)) balance]
  refine law_congr fun ψ => funext fun u => ?_
  simp only [cubeValues, masked, balance, altSum_add, altSum_combination, zero _, mul_zero, sum_const_zero,
    zero_add, Pi.add_apply]
  ring

/-- If one of the cubes has a nonzero sum, then the values are uniform. -/
theorem law_cubeValues_of_ne_zero {x : Fin R → Str n} {i : Fin R} (nonzero : cubeSum f z (x i) ≠ 0) :
    law (cubeValues f z x) = unif (Str a → F3) := by
  refine law_of_surjective (AddMonoidHom.mk' (cubeValues f z x) fun μ μ' => funext fun u => ?_) fun φ => ?_
  · simp only [cubeValues, masked, balance, Prod.fst_add, Prod.snd_add, altSum_add, Pi.add_apply, add_mul,
      sum_add_distrib]
    split_ifs <;> ring
  -- Choose the coefficient of that cube to get the alternating sum of φ. The mask does the rest.
  have square : ∀ y : F3, y ≠ 0 → y * y = 1 := by decide
  obtain ⟨c, same⟩ : ∃ c : Fin R → F3, ∑ j, c j * cubeSum f z (x j) = altSum φ :=
    ⟨fun j => if j = i then altSum φ * cubeSum f z (x i) else 0, by simp [mul_assoc, square _ nonzero]⟩
  refine ⟨(c, φ - fun u => ∑ j, c j * f (x j + corner z u)), funext fun u => ?_⟩
  simp [cubeValues, masked, balance, altSum_sub, altSum_combination, same]

/-- The points x show the answer: either the directions are zero-sum, or one of the cubes at x has a nonzero sum. -/
def Typical (f : Str n → F3) (z : Fin a → Str n) (x : Fin R → Str n) : Prop :=
  ZeroSum f z ∨ ∃ i, cubeSum f z (x i) ≠ 0

/-- At typical points the key holder's pattern has exactly the ideal distribution. -/
theorem Typical.law_pattern {x : Fin R → Str n} (h : Typical f z x) (b : F2) :
    (law fun μ => pattern b (cubeValues f z x μ)) = idealPattern a (answer f z) b := by
  rcases h with zero | ⟨i, nonzero⟩
  · simp only [idealPattern, answer, ite_eq_left zero, ite_true]
    exact law_comp_congr (law_cubeValues_of_zeroSum zero x) (pattern b)
  · have no : ¬ZeroSum f z := fun zero => nonzero (zero _)
    simp only [idealPattern, answer, ite_eq_right no, ite_eq_right (by decide : (0 : F2) ≠ 1)]
    exact law_comp (law_cubeValues_of_ne_zero nonzero) (pattern b)

/-- For a sparse function most points are typical, by the uncertainty principle. -/
theorem pr_not_typical (sparse : Sparse r f) (r_pos : 0 < r) (R_pos : 0 < R) :
    ((unif (Fin R → Str n)).pr fun x => ¬Typical f z x) ≤ r / R := by
  by_cases zero : ZeroSum f z
  · simp only [Typical, zero, true_or, not_true, Law.pr_false]
    positivity
  have often := uncertainty_principle (sparse.cubeSum z) (not_forall.1 zero)
  simp only [Typical, zero, false_or, not_exists]
  rw [pr_unif_forall fun x => ¬cubeSum f z x ≠ 0, Law.pr_not _ fun x => cubeSum f z x ≠ 0, Fintype.card_fin]
  grw [Real.one_sub_pow_le_inv (Law.pr_nonneg ..) (Law.pr_le_one ..), ← often]
  field_simp
  simp

end Mod2Mod3
