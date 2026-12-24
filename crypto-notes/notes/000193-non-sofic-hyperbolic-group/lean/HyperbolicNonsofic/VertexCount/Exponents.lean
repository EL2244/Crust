import HyperbolicNonsofic.VertexCount.Independence

/-!
# Monomials of low degree

Suppose that the extra variables are polynomials of small degree in the main one. Since their exponents are less than
`Q`, they use up little of an allowance of about `Q² / 2` on the degree of a monomial.
-/

namespace HyperbolicNonsofic.Exponents

open Finset Polynomial

variable {q Q : ℕ} {ι : Type} [Fintype ι]

/-- The degree of the monomial when the main variable has degree 1 and the extra variable `l` has degree `weight l`. -/
def degree (e : Exponents q Q ι) (weight : ι → ℕ) : ℕ := e.1 + ∑ l, e.2 l * weight l

theorem exists_polynomial {F : Type} [Field F] (e : Exponents q Q ι) (weight : ι → ℕ) (a b : ι → F) :
    ∃ p : F[X], p.natDegree ≤ e.degree weight ∧ ∀ t, p.eval t = e.eval t fun l => a l + b l * t ^ weight l := by
  refine ⟨e.eval X fun l => C (a l) + C (b l) * X ^ weight l, ?_, by simp [Exponents.eval, eval_prod]⟩
  refine natDegree_mul_le_of_le (natDegree_X_pow_le _) ((natDegree_prod_le _ _).trans (sum_le_sum fun l _ => ?_))
  exact natDegree_pow_le_of_le _ (natDegree_C_add.trans_le (natDegree_C_mul_X_pow_le _ _))

variable [DecidableEq ι]

variable (q Q) in
/-- The monomials of degree less than `n`. -/
def below (weight : ι → ℕ) (n : ℕ) : Finset (Exponents q Q ι) := {e | e.degree weight < n}

/-- The exponent of an extra variable is less than `Q / 2` on average, and the main variable can use the rest. -/
theorem card_below (weight : ι → ℕ) {n : ℕ} (hn : n ≤ q) :
    Q ^ Fintype.card ι * (2 * n - Q * ∑ l, weight l) ≤ 2 * #(below q Q weight n) := by
  let left (c : ι → Fin Q) := n - ∑ l, c l * weight l
  have count : #(below q Q weight n) = ∑ c, left c := by
    rw [below, card_filter, Fintype.sum_prod_type_right]
    refine sum_congr rfl fun c _ => ?_
    simp only [← card_filter, degree, ← Nat.lt_sub_iff_add_lt, Fin.card_filter_val_lt, left]
    omega
  -- Pair each exponent `c` with `Q - 1 - c`.
  let reflect : Equiv.Perm (ι → Fin Q) := .piCongrRight fun _ => Fin.revPerm
  have pair (c) : 2 * n - Q * ∑ l, weight l ≤ left c + left (reflect c) := by
    have : ∑ l, c l * weight l + ∑ l, reflect c l * weight l ≤ Q * ∑ l, weight l := by
      simp only [← sum_add_distrib, ← add_mul, mul_sum]
      exact sum_le_sum fun l _ => Nat.mul_le_mul_right _ (show c l + (Q - (c l + 1)) ≤ Q by omega)
    simp only [left]
    omega
  calc _ = ∑ _ : ι → Fin Q, (2 * n - Q * ∑ l, weight l) := by simp
    _ ≤ ∑ c, (left c + left (reflect c)) := sum_le_sum fun c _ => pair c
    _ = _ := by rw [sum_add_distrib, Equiv.sum_comp reflect, count, two_mul]

end HyperbolicNonsofic.Exponents
