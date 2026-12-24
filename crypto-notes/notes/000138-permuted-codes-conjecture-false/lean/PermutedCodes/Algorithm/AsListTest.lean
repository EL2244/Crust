import PermutedCodes.Algorithm
import PermutedCodes.ListTest

/-!
# The printed algorithm is a case of the list test

`Algorithm.test` spells out its linear system. Here it is identified with a case of the test that `ListTest` analyzes, which
is written in terms of spaces of polynomials.
-/

noncomputable section

namespace PermutedCodes.Algorithm

open Finset MvPolynomial

variable {K : Type} [Field K] [Fintype K] {N T : ℕ}

theorem rows_eq (N : ℕ) : rows N = height 7 N := mod_cast (height_eq 7 N).symm

/-- Undoing a relabeling and a light error pattern, in every way, gives the list. -/
theorem list_eq (y : Fin T → K) : list y = ListTest.candidates 100 y := by
  classical
  ext a
  simp only [list, ListTest.candidates, ListTest.guesses, mem_filter, mem_image, mem_product, mem_univ, true_and]
  constructor
  · exact fun ⟨π, light⟩ => ⟨(π, fun t => y t - π (a t)), sub_mem_errors.2 light, by ext; simp [ListTest.undo]⟩
  · rintro ⟨⟨π, e⟩, light, rfl⟩
    exact ⟨π, sub_mem_errors.1 (by simpa [ListTest.undo] using light)⟩

/-- The equations say that `Ψ` vanishes to order `T` at the candidates. -/
theorem mem_V {y : Fin N → Fin T → K} {last : Fin N} (isLast : last.1 + 1 = N) {Ψ : MvPolynomial (Fin T) K} :
    Ψ ∈ V y ↔ Ψ ∈ ListTest.interpolants (polys K T (2 * T)) 100 y last := by
  have others : ({i : Fin N | i.1 + 1 < N} : Finset _) = univ.erase last := by ext i; simp [Fin.ext_iff]; omega
  refine and_congr ?degree (Iff.trans ?multiplicity mem_vanishing.symm)
  case degree => rw [polys, restrictTotalDegree_eq]; exact mem_restrictSupport.symm
  case multiplicity =>
    simp only [equations, others, list_eq, mem_product, mem_filter, unknowns, mem_monomialsUpToDegree, VanishesToOrder,
      mem_support_iff, Finsupp.sum_id_eq_sum, Finsupp.degree_eq_sum]
    exact ⟨fun h a ha s => not_imp_comm.1 fun low => h s a ⟨by omega, ha⟩,
      fun h s a ⟨low, ha⟩ => not_imp_comm.1 (h a ha s) (by omega)⟩

theorem test_eq (hK : Fintype.card K = 64) :
    test K = ListTest.test K (homogeneous := false) (k := 7) (u := 1) (r := 100) := by
  ext ⟨Q, N, Y⟩
  have order (T : ℕ) : 2 * T / 64 = T / 32 := by omega
  simp only [test, ListTest.test, decide_eq_decide, Bool.cond_false, Nat.div_one, ← two_mul, hK, order]
  rw [← rows_eq]
  exact exists_congr fun last => and_congr_right fun isLast => by simp only [list_eq, mem_V isLast]; rfl

end PermutedCodes.Algorithm
