import Shared.Algebra.Polynomial.Differences
import Shared.Cryptography.Basic

/-!
# Extending a Boolean function to a polynomial of low degree

The inputs of `h` are placed at distinct points `place x` of a grid of side `t` in `m` dimensions, over a prime field. The
extension is a polynomial of degree at most `m t` that vanishes at `place x` exactly when `h x = 0`. Its value at any point
is a fixed linear combination of its values at the next `m t + 1` points of any line.
-/

noncomputable section
namespace PerfectCorrectness.Generator
open Complexity Finset Polynomial

variable {I : Type} [Fintype I] {m t p : ℕ}

/-- The term for `x` vanishes at every point of the grid other than `place x`. -/
def extension (t : ℕ) (place : I → Fin m → ℕ) (h : I → F2) (z : Fin m → ZMod p) : ZMod p :=
  ∑ x with h x = 1, ∏ j, ∏ a ∈ range t with a ≠ place x j, (z j - a)

variable [Fact p.Prime] {place : I → Fin m → ℕ}

/-- The extension determines the function. -/
theorem extension_ne_zero_iff (distinct : Function.Injective place) (grid : ∀ x j, place x j < t) (large : t ≤ p)
    (h : I → F2) (x : I) : extension t place h (fun j => (place x j : ZMod p)) ≠ 0 ↔ h x = 1 := by
  have other (y : I) (ne : y ≠ x) : ∏ j, ∏ a ∈ range t with a ≠ place y j, ((place x j : ZMod p) - a) = 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (distinct.ne ne.symm)
    exact prod_eq_zero (mem_univ j) (prod_eq_zero (mem_filter.2 ⟨mem_range.2 (grid x j), hj⟩) (sub_self _))
  have own : ∏ j, ∏ a ∈ range t with a ≠ place x j, ((place x j : ZMod p) - a) ≠ 0 := by
    refine prod_ne_zero_iff.2 fun j _ => prod_ne_zero_iff.2 fun a ha eq => ?_
    obtain ⟨lt, ne⟩ := mem_filter.1 ha
    exact ne (CharP.natCast_injOn_Iio (ZMod p) p ((mem_range.1 lt).trans_le large) ((grid x j).trans_le large)
      (sub_eq_zero.1 eq).symm)
  rw [extension, sum_filter, sum_eq_single_of_mem x (mem_univ x) fun y _ ne => by rw [other y ne, ite_self]]
  by_cases hx : h x = 1
  · rw [ite_eq_left hx]
    exact iff_of_true own hx
  · simp [hx]

/-- On a line, the extension is a polynomial of low degree in one variable. -/
theorem extension_on_line (h : I → F2) (z r : Fin m → ZMod p) :
    ∃ q : (ZMod p)[X], q.natDegree ≤ m * t ∧ ∀ k, q.eval k = extension t place h fun j => z j + k * r j := by
  refine ⟨∑ x with h x = 1, ∏ j, ∏ a ∈ range t with a ≠ place x j, (C (r j) * X + C (z j - a)),
    natDegree_sum_le_of_forall_le _ _ fun x _ => ?_, fun k => ?_⟩
  · have factor (j : Fin m) : (∏ a ∈ range t with a ≠ place x j, (C (r j) * X + C (z j - a))).natDegree ≤ t :=
      (natDegree_prod_le _ _).trans <| (sum_le_sum fun a _ => natDegree_linear_le).trans <| by
        simpa using card_filter_le (range t) (· ≠ place x j)
    exact (natDegree_prod_le _ _).trans ((sum_le_sum fun j _ => factor j).trans (by simp))
  · simp only [extension, eval_finsetSum, eval_prod, eval_add, eval_mul, eval_C, eval_X]
    exact sum_congr rfl fun x _ => prod_congr rfl fun j _ => prod_congr rfl fun a _ => by ring

/-- The coefficients with which a polynomial of degree below `K` is interpolated at 0 from its values at 1, …, `K`. -/
def interpolationWeight (p K : ℕ) (k : Fin K) : ZMod p := (-1) ^ k.val * K.choose (k + 1)

/-- The value at `z` can be recovered along any direction `r`. -/
theorem extension_interpolate (h : I → F2) (z r : Fin m → ZMod p) : extension t place h z =
    ∑ k, interpolationWeight p (m * t + 1) k * extension t place h fun j => z j + ((k.val + 1 : ℕ) : ZMod p) * r j := by
  obtain ⟨q, degree, hq⟩ := extension_on_line (t := t) (place := place) h z r
  have difference := alternating_sum_choose_mul_eval (Nat.lt_succ_of_le degree)
  rw [sum_range_succ', ← Fin.sum_univ_eq_sum_range, add_eq_zero_iff_neg_eq, ← sum_neg_distrib] at difference
  simp only [hq] at difference
  refine Eq.trans (by simp) (difference.symm.trans (sum_congr rfl fun k _ => ?_))
  rw [interpolationWeight]
  ring

end PerfectCorrectness.Generator
