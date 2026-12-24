import ConstantDepthEncryption.Security.Prover

/-!
# A sum level shortens a sum

This is one round of the sumcheck protocol, with the prover's message masked.
-/

noncomputable section

namespace ConstantDepthEncryption

open Polynomial Finset

variable {F V : Type} [Field F] {h : ℕ}

/-- At a sum level, with `H = h + 1`, the polynomials of degree below `H²` are admissible. The value of one is its sum over the
`H` points `I`. -/
def sumRule (I : Fin (h + 1) ↪ F) : Rule F where
  length := (h + 1) ^ 2
  val g := ∑ i, g.eval (I i)
  unit := Lagrange.interpolate univ I (Pi.single 0 1)
  unit_admissible := degreeLT_mono (by simp [sq]) (Lagrange.interpolate_mem_degreeLT _)
  val_add g a := by
    simp only [eval_add, eval_smul, Lagrange.eval_interpolate_at_node _ I.injective.injOn (mem_univ _)]
    simp [sum_add_distrib, ← mul_sum]

/-- The prover interpolates each factor along the first index of the sum, adds up the products, and adds a random mask. Each child
gets a sum that is `H` times shorter, whose factors are linear combinations of the old ones. -/
theorem sum_level [Fintype F] (I : Fin (h + 1) ↪ F) {W : Submodule F (V → F)} {r : ℕ} {a : V → F}
    (ha : a ∈ sumsOfProducts (h + 1) W (r + 1)) : Reduces [sumRule I] a (sumsOfProducts (h + 1) W r) := by
  obtain ⟨β, u, factors, value⟩ := ha
  let curve j y v : F[X] := Lagrange.interpolate univ I fun i => u (Fin.cons i j) y v
  let Φ v : F[X] := ∑ j, ∏ y, curve j y v
  have admissible v : Φ v ∈ degreeLT F ((h + 1) ^ 2) := by
    have : (Φ v).natDegree ≤ (h + 1) * h := natDegree_sum_le_of_forall_le _ _ fun j _ =>
      (natDegree_prod_le _ _).trans ((sum_le_sum fun y _ => Lagrange.natDegree_interpolate_le _).trans (by simp))
    exact mem_degreeLT_of_natDegree_lt (this.trans_lt (by simp [sq]))
  have sum_eq v : ∑ i, (Φ v).eval (I i) = ∑ j, ∏ y, u j y v := by
    rw [← (Fin.consEquiv fun _ => Fin (h + 1)).sum_comp, Fintype.sum_prod_type]
    simp only [Φ, curve, eval_finsetSum, eval_prod, Lagrange.eval_interpolate_at_node _ I.injective.injOn (mem_univ _)]
    rfl
  let mask (τ : (sumRule I).Mask) v := (sumRule I).maskOf (τ.poly + Φ v) (add_mem τ.admissible (admissible v))
  have message τ v : (sumRule I).poly (a v) (mask τ v) = τ.poly + β • (sumRule I).unit + Φ v := by
    have : (sumRule I).val (τ.poly + Φ v) = (sumRule I).val τ.poly + ∑ j, ∏ y, u j y v := by
      simp only [sumRule, eval_add, sum_add_distrib, sum_eq]
    simp only [Rule.poly, mask, Rule.maskOf, this, τ.val_eq, value]
    module
  refine ⟨law mask, fun v => law_bijective (Finite.injective_iff_bijective.1 fun τ τ' eq => Rule.Mask.ext ?_), fun _ mem x => ?_⟩
  · simpa [message] using congrArg ((sumRule I).poly (a v)) eq
  · obtain ⟨τ, rfl⟩ := mem_support_law.1 mem
    refine ⟨(τ.poly + β • (sumRule I).unit).eval x, fun j y => ∑ i, (Lagrange.basis univ I i).eval x • u (Fin.cons i j) y,
      fun j y => sum_mem fun i _ => W.smul_mem _ (factors _ y), fun v => ?_⟩
    simp [message, Φ, curve, eval_finsetSum, eval_prod, Lagrange.interpolate_apply, mul_comm]

end ConstantDepthEncryption
