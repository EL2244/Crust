import BranchingTimeSpace.Shoup

/-!
# The product is in P

Find an irreducible polynomial of degree `N`, and multiply the five factors as polynomials modulo it.
-/

noncomputable section

namespace BranchingTimeSpace

open Complexity

variable {N : ℕ}

/-- The product of the five blocks, as polynomials modulo the monic polynomial with the lower coefficients `c`. -/
def multiplyBlocks (c : Fin N → Bit) (x : Input N) : Fin N → Bit :=
  [1, 2, 3, 4].foldl (fun u (j : Fin 5) => mulCoordinates c u fun i => x (j, i)) fun i => x (0, i)

/-- The powers of a root of an irreducible polynomial are a basis, in which `multiplyBlocks` is the product. -/
theorem exists_polynomialBasis [NeZero N] {c : Fin N → Bit} (irreducible : Irreducible (monicWith c)) :
    ∃ β : FieldBasis N, IsPolynomialBasis β ∧ ∀ x, prodBit β x = multiplyBlocks c x 0 := by
  have degree := Polynomial.natDegree_eq_of_degree_eq_some (degree_monicWith c)
  have dimension := GaloisField.finrank 2 (NeZero.ne N)
  obtain ⟨θ, root⟩ := FiniteField.exists_aeval_eq_zero (GaloisField 2 N) irreducible (by rw [degree, dimension])
  have independent := linearIndependent_pow (K := Bit) θ
  rw [← minpoly.eq_of_irreducible_of_monic irreducible root (monic_monicWith c), degree] at independent
  let β : FieldBasis N := basisOfLinearIndependentOfCardEqFinrank independent (by simp [dimension])
  have powers (i) : β i = θ ^ i.val := by simp [β]
  refine ⟨β, ⟨θ, powers⟩, fun x => ?_⟩
  have product : ∏ j, factor β x j = ∑ i, multiplyBlocks c x i • β i := by
    simp only [factor, powers, ← ofCoordinates_apply]
    simp only [multiplyBlocks, List.foldl, ofCoordinates_mul root, Fin.prod_univ_five]
  rw [prodBit, product, β.repr_sum_self]

theorem prodInP : ProdInP := by
  obtain ⟨c, fast, irreducible⟩ := findIrreducible
  choose β polynomial product using fun N : ℕ => exists_polynomialBasis (c := c (N + 1)) (irreducible _ N.succ_pos)
  refine ⟨β, polynomial, ?_⟩
  simp only [product]
  polytime [PTime.neg']

end BranchingTimeSpace
