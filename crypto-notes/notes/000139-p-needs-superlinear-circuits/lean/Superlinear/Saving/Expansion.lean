import Superlinear.Saving.Interpolation

/-! # Expanding a product, with a weight on each term (Steps 2, 4 and 5 of Lemma 11.1)

Expanding `∏ᵢ (α i + β i)` gives one term for each set `S` of positions, the positions at which `α` is taken. We give
that term a weight `f |S|`. If `α i` and `β i` are themselves sums, the expansion is a sum over words, and we count the
words whose weight can be nonzero. Here `α i` and `β i` are any integers. -/

namespace Superlinear.Crossing
open Finset
variable {T : Type} {N : ℕ}

/-- The expansion of `∏ᵢ (α i + β i)`, in which a term with `j` factors `α` has the weight `f j`. -/
def expansion (f : ℕ → ℤ) (α β : Fin N → ℤ) : ℤ := ∑ S : Finset (Fin N), f #S * ((∏ i ∈ S, α i) * ∏ i ∈ Sᶜ, β i)

theorem expansion_add (f g : ℕ → ℤ) (α β : Fin N → ℤ) :
    expansion (fun j => f j + g j) α β = expansion f α β + expansion g α β := by
  simp only [expansion, add_mul, sum_add_distrib]

/-- With an exponential weight, such as the sign, the expansion is a product. -/
theorem expansion_pow (t : ℤ) (α β : Fin N → ℤ) : expansion (t ^ ·) α β = ∏ i, (t * α i + β i) := by
  simp only [expansion, Fintype.prod_add, prod_mul_distrib, prod_const, mul_assoc]

/-- A binomial coefficient counts the subsets `R` of `S`. So a polynomial weight of low degree leaves only terms with
few factors `α`, whose other factors are `α + β`. -/
theorem expansion_newton (c : ℕ → ℤ) (α β : Fin N → ℤ) :
    expansion (newton c) α β = expansion c α fun i => α i + β i := by
  have subsets (S : Finset (Fin N)) : newton c #S = ∑ R ∈ S.powerset, c #R := by
    simp only [newton, sum_powerset_apply_card, nsmul_eq_mul]
  have supersets (R : Finset (Fin N)) :
      (∏ i ∈ R, α i) * ∏ i ∈ Rᶜ, (α i + β i) = ∑ S with R ⊆ S, (∏ i ∈ S, α i) * ∏ i ∈ Sᶜ, β i :=
    calc _ = ∏ i, (α i + if i ∉ R then β i else 0) := by
          rw [← prod_mul_prod_compl R]
          congr 1 <;> exact prod_congr rfl (by simp +contextual)
      _ = _ := by
          simp only [Fintype.prod_add, prod_ite_zero, sum_filter, mul_ite, mul_zero, mem_compl, not_imp_not, subset_iff]
  simp only [expansion, subsets, supersets, sum_mul, mul_sum]
  exact sum_comm' (by simp)

/-! ## Words -/

/-- The number of marked letters in a word. -/
def marks (marked : T → Bool) (word : Fin N → T) : ℕ := #{i | marked (word i)}

theorem marks_add_unmarked (marked : T → Bool) (word : Fin N → T) : marks marked word + marks (!marked ·) word = N := by
  simpa [marks] using card_filter_add_card_filter_not (s := univ) fun i => marked (word i)

variable [Fintype T]

/-- Let `α i` be the sum of the numbers `W i x` over the marked letters `x`, and `β i` their sum over the other letters.
Then the expansion is a sum over words. -/
theorem sum_words (marked : T → Bool) (f : ℕ → ℤ) (W : Fin N → T → ℤ) :
    ∑ word : Fin N → T, f (marks marked word) * ∏ i, W i (word i) =
      expansion f (fun i => ∑ x, if marked x then W i x else 0) fun i => ∑ x, if marked x then 0 else W i x := by
  -- Sort the words by the set `S` of their marked positions.
  let positions (word : Fin N → T) : Finset (Fin N) := {i | marked (word i)}
  rw [← sum_fiberwise univ positions]
  refine sum_congr rfl fun S _ => ?_
  calc _ = ∑ word with positions word = S, f #S * ∏ i, W i (word i) :=
        sum_congr rfl fun word member => by rw [← (mem_filter.1 member).2, marks]
    _ = f #S * ∏ i, ∑ x with marked x ↔ i ∈ S, W i x := by
        rw [prod_univ_sum, mul_sum]
        exact sum_congr (by simp [positions, Finset.ext_iff]) fun _ _ => rfl
    _ = _ := by
        rw [← prod_mul_prod_compl S]
        congr 2 <;> exact prod_congr rfl (by simp +contextual [sum_ite])

/-- Few words have `a` or more marks. Give each marked letter the weight `2 ^ e` and the others the weight 1, so that
the alphabet weighs `total`. Then each of these words weighs at least `2 ^ (e * a)`, and all words weigh `total ^ N`. -/
theorem few_words (marked : T → Bool) (e total a : ℕ) {S : Finset (Fin N → T)}
    (many : ∀ word ∈ S, a ≤ marks marked word) (alphabet : (∑ x, 2 ^ (e * if marked x then 1 else 0)) = total) :
    #S * 2 ^ (e * a) ≤ total ^ N :=
  calc _ ≤ ∑ word ∈ S, 2 ^ (e * marks marked word) :=
        card_nsmul_le_sum _ _ _ fun word h => Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left e (many word h))
    _ ≤ ∑ word : Fin N → T, 2 ^ (e * marks marked word) := sum_le_sum_of_subset (subset_univ S)
    _ = total ^ N := by
        rw [← alphabet, Fintype.sum_pow]
        simp only [marks, card_filter, mul_sum, prod_pow_eq_pow_sum]

/-- Taking logarithms in such a bound, where `p / q` is at least the logarithm of `total`. -/
theorem le_two_pow_of_log (p q : ℕ) {n b total r : ℕ} (bound : n * 2 ^ b ≤ total ^ N)
    (log : total ^ q ≤ 2 ^ p ∧ q ≠ 0) (exponents : p * N ≤ (r + b) * q) : n ≤ 2 ^ r := by
  refine Nat.le_of_mul_le_mul_right (bound.trans ((Nat.pow_le_pow_iff_left log.2).1 ?_)) (Nat.two_pow_pos b)
  calc (total ^ N) ^ q = (total ^ q) ^ N := pow_right_comm _ _ _
    _ ≤ 2 ^ (p * N) := (Nat.pow_le_pow_left log.1 N).trans (pow_mul 2 p N).ge
    _ ≤ 2 ^ ((r + b) * q) := Nat.pow_le_pow_right two_pos exponents
    _ = (2 ^ r * 2 ^ b) ^ q := by rw [pow_mul, pow_add]

end Superlinear.Crossing
