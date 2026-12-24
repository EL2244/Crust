import AaronsonAmbainis.Determinant.Matrix
import AaronsonAmbainis.Determinant.Order
import Shared.Algebra.MvPolynomial.Basic

/-!
# At most one root at zero for each edge that leaves the set

This is Step 1 of the proof of Lemma 5.1. Each edge inside `A` in direction `j` puts two roots of the determinant at
`tⱼ = ±1`, and the degree leaves room for only one more root for each edge that leaves `A`. Since we follow a single lowest
monomial, the directions can be treated one at a time.
-/

noncomputable section
namespace AaronsonAmbainis.Determinant
open Finset MvPolynomial

variable {ι : Type} [DecidableEq ι]

@[simp] theorem flipBits_flipBits (S : Finset ι) (s : ι → Bool) : flipBits S (flipBits S s) = s := by
  funext j
  by_cases h : j ∈ S <;> simp [flipBits, h]

@[simp] theorem flipBits_singleton_self (j : ι) (s : ι → Bool) : flipBits {j} s j = !s j := by simp [flipBits]

variable [Fintype ι] (A : Finset (ι → Bool)) (j : ι)

/-- The edges inside `A` in direction `j`, each named by its lower end. -/
def innerEdges : Finset (ι → Bool) := {s ∈ A | flipBits {j} s ∈ A ∧ s j = false}

/-- In direction `j`, each point of `A` is an end of an inner edge or of an edge that leaves `A`. -/
theorem card_innerEdges : 2 * #(innerEdges A j) + #{s ∈ A | flipBits {j} s ∉ A} = #A := by
  have upper_ends : #{s ∈ A | flipBits {j} s ∈ A ∧ ¬s j = false} = #(innerEdges A j) :=
    card_bij' (fun s _ => flipBits {j} s) (fun s _ => flipBits {j} s) (by simp +contextual [innerEdges])
      (by simp +contextual [innerEdges]) (by simp) (by simp)
  have by_end := card_filter_add_card_filter_not (s := {s ∈ A | flipBits {j} s ∈ A}) (· j = false)
  rw [filter_filter, filter_filter, upper_ends, ← innerEdges] at by_end
  rw [two_mul, by_end, card_filter_add_card_filter_not]

/-- Subtracting `tⱼ` times the column of a neighbour clears an entry, or multiplies it by `1 - tⱼ²`. -/
theorem dvd_sub_neighbour (u s : ι → Bool) : 1 - X j ^ 2 ∣ agreement u s - agreement u (flipBits {j} s) * X j := by
  have others : (∏ k ∈ univ.erase j, if u k = flipBits {j} s k then X k else 1 : MvPolynomial ι ℝ) =
      ∏ k ∈ univ.erase j, if u k = s k then X k else 1 :=
    prod_congr rfl fun k hk => by simp [flipBits, ne_of_mem_erase hk]
  rw [agreement, agreement, ← mul_prod_erase _ _ (mem_univ j), ← mul_prod_erase _ _ (mem_univ j), others,
    mul_right_comm, ← sub_mul, flipBits_singleton_self]
  refine Dvd.dvd.mul_right ?_ _
  cases u j <;> cases s j <;> simp [sq]

/-- Each inner edge in direction `j` gives the determinant a factor `1 - tⱼ²`. -/
theorem innerEdges_dvd_det : (1 - X j ^ 2) ^ #(innerEdges A j) ∣ (agreementMatrix A).det := by
  -- Multiplying by `1 - E` does the subtraction for all these edges. They share no ends, so `1 + E` undoes it.
  let E : Matrix A A (MvPolynomial ι ℝ) := .of fun z s => if z.1 = flipBits {j} s.1 ∧ s.1 j = false then X j else 0
  have square : E * E = 0 := Matrix.ext fun u s => sum_eq_zero fun z _ => by
    by_cases h : z.1 = flipBits {j} s.1 ∧ s.1 j = false <;> simp [E, h]
  have undo : agreementMatrix A = agreementMatrix A * (1 - E) * (1 + E) := by
    rw [Matrix.mul_assoc, Matrix.sub_mul, Matrix.mul_add E, square]
    simp
  have column (u s : A) (inner : s.1 ∈ innerEdges A j) : 1 - X j ^ 2 ∣ (agreementMatrix A * (1 - E)) u s := by
    obtain ⟨-, mem, lower⟩ := mem_filter.1 inner
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, Matrix.mul_apply,
      Fintype.sum_eq_single ⟨_, mem⟩ fun z ne => by simp [E, Subtype.coe_ne_coe.2 ne]]
    simpa [E, agreementMatrix, lower] using dvd_sub_neighbour j u.1 s.1
  have factors : (1 - X j ^ 2 : MvPolynomial ι ℝ) ^ #(innerEdges A j) =
      ∏ s : A, if s.1 ∈ innerEdges A j then 1 - X j ^ 2 else 1 := by
    rw [prod_coe_sort A fun s => if s ∈ innerEdges A j then 1 - X j ^ 2 else 1, prod_ite_mem, prod_const, innerEdges,
      inter_eq_right.2 (filter_subset _ _)]
  rw [undo, Matrix.det_mul, Matrix.det_apply', factors]
  refine (dvd_sum fun σ _ => (prod_dvd_prod_of_dvd _ _ fun s _ => ?_).mul_left _).mul_right _
  split_ifs with inner
  exacts [column _ s inner, one_dvd _]

/-- **The upper bound.** In a lowest monomial of the determinant, the exponent of `tⱼ` is at most the number of edges that
leave `A` in direction `j`. -/
theorem exponent_le_boundary {ν : ι →₀ ℕ} (lowest : IsLowestMonomial (agreementMatrix A).det ν) :
    ν j ≤ #{s ∈ A | flipBits {j} s ∉ A} := by
  obtain ⟨P, hP⟩ := innerEdges_dvd_det A j
  rw [mul_comm] at hP
  have mem : ν ∈ P.support := mem_support_of_lowest_mul (hP ▸ lowest) (by simp)
  have quadratic : Finsupp.single j 2 ∈ (1 - X j ^ 2 : MvPolynomial ι ℝ).support := by
    simp [coeff_one, coeff_X_pow, eq_comm (a := (0 : ι →₀ ℕ))]
  have factor_ne := support_nonempty.1 ⟨_, quadratic⟩
  have degree := degreeOf_det_le_card A j
  rw [hP, degreeOf_mul_eq (support_nonempty.1 ⟨_, mem⟩) (pow_ne_zero _ factor_ne), degreeOf_pow_eq _ _ _ factor_ne] at degree
  have two := Nat.mul_le_mul_left #(innerEdges A j) (monomial_le_degreeOf j quadratic)
  rw [Finsupp.single_eq_same] at two
  linarith [monomial_le_degreeOf j mem, card_innerEdges A j]

end AaronsonAmbainis.Determinant
