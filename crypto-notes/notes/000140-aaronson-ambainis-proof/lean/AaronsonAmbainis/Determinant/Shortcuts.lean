import AaronsonAmbainis.Determinant.Matrix
import AaronsonAmbainis.Determinant.Order

/-!
# At least `κ s` roots at zero for each point `s`

This is Step 2 of the proof of Lemma 5.1. Column `s` is replaced by a combination of the columns that `s` reaches by flips
inside `Q s`. This cancels the entries that its antipode can reach by a shortcut, and the other entries are far from the
antipode. At `t = 0` the operation is the identity, so the sets `Q s` need not fit together in any way.
-/

noncomputable section
namespace AaronsonAmbainis.Determinant
open Finset MvPolynomial

variable {ι : Type} [Fintype ι] [DecidableEq ι] (A : Finset (ι → Bool)) (Q : (ι → Bool) → Finset ι)

/-- The matrix `N` of the column operations. In column `s`, the point reached by flipping `S ⊆ Q s` has the coefficient
`∏ j ∈ S, -tⱼ`. -/
def shortcutMatrix : Matrix A A (MvPolynomial ι ℝ) :=
  .of fun z s => ∑ S ∈ (Q s.1).powerset, if z.1 = flipBits S s.1 then ∏ j ∈ S, -X j else 0

/-- At `t = 0` the column operations do nothing. -/
theorem constantCoeff_det_shortcutMatrix : constantCoeff (shortcutMatrix A Q).det = 1 := by
  suffices constantCoeff.mapMatrix (shortcutMatrix A Q) = 1 by rw [RingHom.map_det, this, Matrix.det_one]
  ext z s
  have no_flip : flipBits ∅ s.1 = s.1 := funext fun j => by simp [flipBits]
  show constantCoeff (∑ S ∈ _, _) = _
  rw [map_sum, sum_eq_single_of_mem ∅ (by simp)]
  · by_cases h : z = s <;> simp [no_flip, Matrix.one_apply, h]
  · intro S _ ne
    split_ifs <;> simp [ne]

/-- The combination of all the columns reached from `s` by flips inside `T`. It cancels the rows that agree with `s` somewhere
in `T`. -/
theorem sum_flips (T : Finset ι) (u s : ι → Bool) :
    ∑ S ∈ T.powerset, agreement u (flipBits S s) * ∏ j ∈ S, -X j =
      (∏ j ∈ T, if u j = s j then 0 else 1 - X j ^ 2) * ∏ j ∈ Tᶜ with u j = s j, X j := by
  have bit (j : ι) : (if u j = s j then 0 else 1 - X j ^ 2 : MvPolynomial ι ℝ) =
      (if u j = !s j then X j else 1) * -X j + if u j = s j then X j else 1 := by
    cases u j <;> cases s j <;> simp <;> ring
  simp only [bit, prod_add, sum_mul]
  refine sum_congr rfl fun S hS => ?_
  have sub := mem_powerset.1 hS
  rw [agreement, ← prod_mul_prod_compl T, ← prod_sdiff sub, prod_mul_distrib, prod_filter,
    show ∀ p q r n : MvPolynomial ι ℝ, p * q * r * n = q * n * p * r by intros; ring]
  refine congrArg₂ _ (congrArg₂ _ (congrArg₂ _ ?_ rfl) ?_) ?_ <;> refine prod_congr rfl fun j hj => ?_
  · simp [flipBits, hj]
  · simp [flipBits, (mem_sdiff.1 hj).2]
  · simp [flipBits, mt (@sub j) (mem_compl.1 hj)]

/-- The column operations use only those of these columns that belong to `A`. -/
theorem mul_shortcutMatrix_apply (u s : A) : (agreementMatrix A * shortcutMatrix A Q) u s =
    ∑ S ∈ (Q s.1).powerset with flipBits S s.1 ∈ A, agreement u.1 (flipBits S s.1) * ∏ j ∈ S, -X j := by
  simp only [Matrix.mul_apply, agreementMatrix, shortcutMatrix, Matrix.of_apply, mul_sum, sum_filter, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [sum_coe_sort A fun z => if z = flipBits S s.1 then agreement u.1 z * ∏ j ∈ S, -X j else 0, sum_ite_eq']

/-- **The lower bound.** After the column operations, every entry of column `s` has order at least `κ`. -/
theorem order_of_column {a : ι → ℝ} {κ : ℝ} (nonneg : ∀ j, 0 ≤ a j) (u s : A)
    (stays_in : ∀ S, ∑ j ∈ S, a j < κ → S ⊆ Q s.1 → flipBits S s.1 ∈ A)
    (stays_out : ∀ S, ∑ j ∈ S, a j < κ → Disjoint S (Q s.1) → flipBits S s.1ᶜ ∉ A) :
    (agreementMatrix A * shortcutMatrix A Q) u s ∈ orderAtLeast a κ := by
  have split := sum_filter_add_sum_filter_not (Q s.1).powerset (flipBits · s.1 ∈ A)
    fun S => agreement u.1 (flipBits S s.1) * ∏ j ∈ S, -X j
  rw [mul_shortcutMatrix_apply, eq_sub_of_add_eq split, sum_flips]
  refine sub_mem ?_ (sum_mem fun S hS => ?_)
  · by_cases shortcut : ∃ j ∈ Q s.1, u.1 j = s.1 j
    · -- The way from the antipode to `u` uses a shortcut, and the entry has been cancelled.
      obtain ⟨j, hj, agree⟩ := shortcut
      rw [prod_eq_zero hj (by rw [ite_eq_left agree]), zero_mul]
      exact zero_mem _
    · -- It uses none, so it is expensive.
      refine mem_orderAtLeast_of_dvd nonneg (not_lt.1 fun cheap => stays_out _ cheap ?_ ?_) (dvd_mul_left _ _)
      · exact disjoint_left.2 fun j hj => mem_compl.1 (mem_filter.1 hj).1
      · convert u.2 using 1
        funext j
        have := not_exists.1 shortcut j
        cases hu : u.1 j <;> cases hs : s.1 j <;> simp [hu, hs] at this <;> simp [flipBits, hu, hs, this]
  · -- The columns that are missing from `A` have expensive coefficients.
    obtain ⟨sub, missing⟩ := mem_filter.1 hS
    exact mem_orderAtLeast_of_dvd nonneg (not_lt.1 fun cheap => missing (stays_in S cheap (mem_powerset.1 sub)))
      ((prod_dvd_prod_of_dvd _ _ fun j _ => dvd_neg.2 dvd_rfl).mul_left _)

end AaronsonAmbainis.Determinant
