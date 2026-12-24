import Shared.Algebra.MvPolynomial.Leading
import Shared.Algebra.MvPolynomial.Multilinear

/-!
# Products of linear combinations, and polynomials as functions of bits
-/

noncomputable section

namespace Nechiporuk

open Finset MvPolynomial Submodule

variable {K A ι J S : Type} [Field K] [CommRing A] [Algebra K A]

/-- A product of linear combinations is a linear combination of products. -/
theorem prod_mem_span_prod [Fintype J] [Fintype ι] {F : ι → A} {a : J → A} (h : ∀ j, a j ∈ span K (Set.range F)) :
    ∏ j, a j ∈ span K (Set.range fun y : J → ι => ∏ j, F (y j)) := by
  classical
  choose c hc using fun j => (mem_span_range_iff_exists_fun K).1 (h j)
  simp only [← hc, Fintype.prod_sum, Algebra.smul_def, prod_mul_distrib, ← map_prod]
  exact sum_mem fun y _ => Algebra.smul_def (R := K) (A := A) _ _ ▸ smul_mem _ _ (subset_span ⟨y, rfl⟩)

/-- Replacing every positive exponent by 1 makes no monomial heavier. So a square-free leading monomial stays in the lead. -/
theorem isLeadingMonomial_multilinearize {w : ι → ℤ} (hw : ∀ i, 0 ≤ w i) {p : MvPolynomial ι K} {T : Finset ι}
    (h : IsLeadingMonomial w p (setExponents T)) : IsLeadingMonomial w p.multilinearize (setExponents T) := by
  have lighter (s : ι →₀ ℕ) : Finsupp.weight w (setExponents s.support) ≤ Finsupp.weight w s := by
    rw [setExponents, map_sum, Finsupp.weight_apply w s]
    refine sum_le_sum fun i hi => ?_
    rw [Finsupp.weight_single]
    exact nsmul_le_nsmul_left (hw i) (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hi))
  have := isLeadingMonomial_sum_monomial (w := w) (I := p.support) (s := fun s => setExponents s.support)
    (a := fun s => p.coeff s) (mem_support_iff.2 h.coeff_ne_zero) h.coeff_ne_zero fun s hs ne _ => by
      rw [support_setExponents]
      exact (lighter s).trans_lt (h.weight_lt s hs ne)
  simpa only [multilinearize, prod_X_eq_monomial, C_mul_monomial, mul_one, support_setExponents] using this

/-- Polynomials with distinct square-free leading monomials are linearly independent even as functions of bits. -/
theorem linearIndependent_on_cube [Fintype S] {w : ι → ℤ} (hw : ∀ i, 0 ≤ w i) {p : S → MvPolynomial ι K}
    {T : S → Finset ι} (leading : ∀ s, IsLeadingMonomial w (p s) (setExponents (T s)))
    (distinct : Function.Injective fun s => setExponents (T s)) :
    LinearIndependent K fun s (x : ι → Bool) => eval (cubePoint x) (p s) := by
  refine Fintype.linearIndependent_iff.2 fun c zero => Fintype.linearIndependent_iff.1
    (IsLeadingMonomial.linearIndependent (fun s => isLeadingMonomial_multilinearize hw (leading s)) distinct) c ?_
  simp only [smul_eq_C_mul]
  refine (IsMultilinear.sum fun s _ => (isMultilinear_multilinearize _).C_mul _).eq_zero fun x => ?_
  simpa [eval_multilinearize (cubePoint_mul_self x)] using congrFun zero x

end Nechiporuk
