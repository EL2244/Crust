import DecodingHard.Weights
import DecodingHard.Circuits
import Shared.Algebra.Counting.RandomMatrix
import Shared.Algebra.MvPolynomial.FiniteField
import Shared.LinearAlgebra.Determinant
import Shared.Probability.Triangular

/-!
# The constant cannot be improved (Example 5.2)

For the equations `x₁ = ⋯ = xₙ = 0`, a subcube of dimension `r` is spurious. An odd number of its points can pass `r` tests only if
the linear parts of the tests on the subcube are independent, and this has probability `γ r`.
-/

noncomputable section

namespace DecodingHard

open Complexity Finset Matrix

variable {r m : ℕ}

theorem pr_isUnit_eq_γ (r : ℕ) : (unif (Matrix (Fin r) (Fin r) F2)).pr IsUnit = γ r := by
  rw [pr_isUnit, independentFraction, Fintype.card_fin, ZMod.card, γ, ← prod_range_reflect]
  refine prod_congr rfl fun j hj => ?_
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt (mem_range.1 hj)
  rw [show j + i + 1 - 1 - j = i by omega]
  push_cast
  field_simp
  ring

/-- If the linear parts of the tests have a kernel, then the survivors come in pairs. -/
theorem isUnit_of_odd_survivors {a : Fin r → Test r} (odd : word id r 1 a = 1) :
    IsUnit (Matrix.of fun i j : Fin r => a i j.succ) := by
  refine (isUnit_iff_det_ne_zero ..).2 fun singular => ?_
  obtain ⟨v, nonzero, kernel⟩ := exists_mulVec_eq_zero_iff.2 singular
  have shift (i z) : test (a i) (z + v) = test (a i) z := by
    have : ∑ j : Fin r, a i j.succ * v j = 0 := congrFun kernel i
    simp [test, dotProduct, Fin.sum_univ_succ, mul_add, sum_add_distrib, this]
  refine zero_ne_one ((sum_ninvolution (s := univ) (f := fun z => 1 * ∏ i, test (a i) z) (· + v) (fun z => ?_)
    (fun z _ => by simpa using nonzero) (fun _ => mem_univ _) fun z => add_add_cancel_right z v).symm.trans odd)
  simp only [shift]
  exact F2.module_add_self _

/-- The assignments to `r + m` variables of which the last `m` are zero. -/
def subcube (r m : ℕ) : Assignments (r + m) := ∑ w : Word r, only (Fin.append w 0)

theorem subcube_dotProduct (f : Word (r + m) → F2) : subcube r m ⬝ᵥ f = 1 ⬝ᵥ fun w : Word r => f (Fin.append w 0) := by
  simp only [subcube, sum_dotProduct, only_dotProduct, one_dotProduct]

theorem degree_on_subcube {f : Word (r + m) → F2} {d : ℕ} (hf : HasDegreeLE f d) :
    HasDegreeLE (fun w : Word r => f (Fin.append w 0)) d :=
  hf.comp_affine fun i => by
    induction i using Fin.addCases with
    | left i => simpa using hasDegreeLE_apply i
    | right i => simpa using HasDegreeLEIn.const 0

/-- **Example 5.2.** With all tests in use, and any number `n ≥ r` of variables, some spurious set of even size has a word of
relative weight exactly `γ r`. -/
theorem γ_is_attained (hr : 1 ≤ r) {n : ℕ} (hn : r ≤ n) : ∃ (Q : QuadraticSystem) (T : Assignments Q.n),
    Q.n = n ∧ Q.solutions = {0} ∧ Spurious Q r T ∧ T ⬝ᵥ 1 = 0 ∧ rwt (word (id : Test Q.n → _) r T) = γ r := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  let Q : QuadraticSystem := ⟨r + m, List.ofFn fun i => vecMulVec (Test.var i) Test.one⟩
  have equation (i : Fin (r + m)) : quadratic (vecMulVec (Test.var i) Test.one) = fun z => z i :=
    funext fun z => by rw [quadratic_vecMulVec]; simp
  have one : Q.solutions = {0} := Set.ext fun z : Word (r + m) =>
    List.forall_mem_ofFn_iff.trans (Iff.trans (forall_congr' fun i => (congrFun (equation i) z).congr_left) funext_iff.symm)
  have unique : Q.solutions.Subsingleton := one ▸ Set.subsingleton_singleton
  have cancels {f : Word (r + m) → F2} {d} (hf : HasDegreeLE f d) (lt : d < r) : subcube r m ⬝ᵥ f = 0 :=
    (subcube_dotProduct f).trans ((one_dotProduct _).trans ((degree_on_subcube hf).sum_eq_zero (by simpa using lt)))
  have spurious : Spurious Q r (subcube r m) := by
    refine ⟨fun two => List.forall_mem_ofFn_iff.2 fun i g hg => ?_, fun h => ?_⟩
    · exact cancels (((hasDegreeLE_apply i).congr fun z => (congrFun (equation i) z).symm).mul hg) (by omega)
    rcases honest_cases unique h with empty | ⟨z, -, solution⟩
    · have all : (1 : Assignments r) ∈ invisible r r := mem_invisible.2 fun f hf => by
        have := mem_invisible.1 empty (fun z : Word (r + m) => f fun i => z (Fin.castAdd m i))
          (hf.comp_affine fun i => hasDegreeLE_apply (Fin.castAdd m i))
        rw [subcube_dotProduct] at this
        simpa only [Fin.append_left] using this
      have : 2 ^ (r + 1) ≤ Fintype.card (Word r) := (le_card_of_invisible all one_ne_zero).trans hammingNorm_le_card_fintype
      simp [Nat.pow_le_pow_iff_right] at this
    · have := mem_invisible.1 solution 1 (.const 1)
      rw [sub_dotProduct, sub_eq_zero, only_dotProduct] at this
      exact zero_ne_one ((cancels (d := 0) (.const 1) hr).symm.trans this)
  refine ⟨Q, subcube r m, rfl, one, spurious, cancels (d := 0) (.const 1) hr, le_antisymm ?_ ?_⟩
  · have odd (a : Fin r → Test (r + m)) (h : word id r (subcube r m) a = 1) :
        IsUnit (Matrix.of fun i j : Fin r => a i (Fin.castAdd m j).succ) := by
      refine isUnit_of_odd_survivors (a := fun i => Fin.cons (a i 0) fun j => a i (Fin.castAdd m j).succ) (Eq.trans ?_ h)
      rw [word_apply, word_apply, subcube_dotProduct]
      simp [test, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_add]
    rw [rwt_eq_pr, ← pr_isUnit_eq_γ]
    exact (Law.pr_mono _ odd).trans_eq (pr_unif_comp
      (law_restrict₂ Function.injective_id ((Fin.succ_injective _).comp (Fin.castAdd_injective r m))) fun A => IsUnit (Matrix.of A))
  · have unbiased : (law (id : Test (r + m) → _)).SmallBias 0 := fun χ nonzero => by
      rw [show law id = unif (Test (r + m)) from law_id, bias_unif, ite_eq_right nonzero, abs_zero]
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hr
    simpa using spurious.le_rwt_word unique unbiased zero_le_one

end DecodingHard
