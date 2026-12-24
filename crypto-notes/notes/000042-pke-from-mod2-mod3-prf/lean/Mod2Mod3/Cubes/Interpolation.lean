import Mod2Mod3.Cubes.Arithmetic
import Mod2Mod3.Cubes.Repetition
import Mod2Mod3.Cubes.Sparse
import Mod2Mod3.Prediction.Basic
import Shared.Complexity.Math.Sizes
import Shared.Cryptography.Noise.Elimination

/-! # From the candidates to the function

Suppose that f is a combination of known characters. Then each example is a linear equation in the coefficients, and Gaussian
elimination finds a solution. By the uncertainty principle, after a few random equations every solution gives the function f. -/

noncomputable section
namespace Mod2Mod3
open Complexity Cryptography Cryptography.Noise
open scoped Matrix

variable {n M T : ℕ} {J : Type} [Fintype J]

/-- The values at x of the characters κ. -/
def characters (κ : J → Str n) (x : Str n) : J → F3 := fun j => character (κ j) x

/-- Some combination of the characters κ vanishes at all the points x, although it is not zero. -/
def Ambiguous (κ : J → Str n) (x : Fin M → Str n) : Prop :=
  ∃ β, (∃ x', characters κ x' ⬝ᵥ β ≠ 0) ∧ ∀ i, characters κ (x i) ⬝ᵥ β = 0

/-- For T characters this rarely happens at 3T² random points: each of the 3^T combinations has a chance of at most 8^-T. -/
theorem pr_ambiguous_le (pos : 0 < T) (few : Fintype.card J ≤ T) (κ : J → Str n) :
    (unif (Fin (3 * T * T) → Str n)).pr (Ambiguous κ) ≤ 1 / T := by
  classical
  refine (Law.pr_exists_le_card_mul_const _ (p := 1 / 2 ^ (3 * T)) fun β => ?_).trans ?_
  · by_cases nonzero : ∃ x', characters κ x' ⬝ᵥ β ≠ 0
    · have sparse : Sparse T (characters κ · ⬝ᵥ β) := (sparse_of_eq_sum β κ fun x => dotProduct_comm ..).mono few
      exact le_trans (Law.pr_mono _ fun x h i => not_not.2 (h.2 i))
        (pr_misses_le pos (uncertainty_principle sparse nonzero) (mul_comm ..).le)
    · exact (Law.pr_eq_zero _ fun _ h => nonzero h.1).trans_le (by positivity)
  · rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), Fintype.card_fun, ZMod.card]
    norm_cast
    calc 3 ^ Fintype.card J * T ≤ 4 ^ T * 2 ^ T := Nat.mul_le_mul (by gcongr <;> norm_num) Nat.lt_two_pow_self.le
      _ = _ := by rw [← mul_pow, pow_mul]; norm_num

variable [DecidableEq J]

/-- Solve the equations that the examples give, and evaluate the solution at x. -/
def interpolate (κ : J → Str n) (known : Fin M → Str n × F3) (x : Str n) : F3 :=
  characters κ x ⬝ᵥ generalizedInverse (.of fun i => characters κ (known i).1) *ᵥ fun i => (known i).2

/-- Unless the points are ambiguous, interpolation evaluates every combination of the characters correctly. -/
theorem interpolate_eq {κ : J → Str n} {α : J → F3} {f : Str n → F3} (eq : ∀ x, f x = characters κ x ⬝ᵥ α) {x : Fin M → Str n}
    (clear : ¬Ambiguous κ x) (x' : Str n) : interpolate κ (examplesAt f x) x' = f x' := by
  obtain rfl : f = (characters κ · ⬝ᵥ α) := funext eq
  let A : Matrix (Fin M) J F3 := .of fun i => characters κ (x i)
  have solves : A *ᵥ (generalizedInverse A *ᵥ A *ᵥ α - α) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mul_generalizedInverse_mul, sub_self]
  by_contra wrong
  exact clear ⟨_, ⟨x', (dotProduct_sub ..).trans_ne (sub_ne_zero.2 wrong)⟩, congrFun solves⟩

theorem hasCirc_interpolate (two : 2 ≤ T) (short : n ≤ T) (equations : M ≤ T) (unknowns : Fintype.card J ≤ T) :
    HasCirc (fun w : (J → Str n) × (Fin M → Str n × F3) × Str n => interpolate w.1 w.2.1 w.2.2) (T ^ 22) := by
  have row {x : (J → Str n) × (Fin M → Str n × F3) × Str n → Str n} (free : IsProj x) :
      HasCirc (fun w => characters w.1 (x w)) (Fintype.card J * (2 * n + 10)) :=
    .pi_const fun j => hasCirc_character (by fun_prop) free
  have rows := HasCirc.pi_const (δ := fun _ : Fin M => J → F3) fun i => row (x := fun w => (w.2.1 i).1) (by fun_prop)
  have inverse := hasCirc_generalizedInverse ringCirc_F3 ((HasCirc.table _).mono (by simp))
    ((Fintype.card_fin M).trans_le equations) unknowns
  refine (ringCirc_F3.dotProduct (row (by fun_prop))
    (ringCirc_F3.mulVec (t := 0) (inverse.comp rows) (IsProj.hasCirc (by fun_prop)))).mono ?_
  rw [Fintype.card_fin]
  monomial_bound two

end Mod2Mod3
