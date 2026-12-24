import FregeModP.Counting.Overlap.TopRow
/-!
# The recording tableau of a random permutation

Its shape follows the Plancherel measure, and given the shape it is uniform. We take this as the definition. That the
first entries of the tableau have the same law then follows from the branching rule, without any permutations.
-/
noncomputable section
namespace FregeModP.Overlap
open Finset YoungDiagram
open scoped Nat
variable {n : ℕ} {A : Finset ℕ}

/-- The probability f^λ / n! of a tableau of shape λ. -/
def plancherel (T : StandardTableau n) : ℝ := T.shape.numTableaux / n !

/-- The probability that all of `A` lies in the top row of a random tableau with `n` entries. -/
def topProb (n : ℕ) (A : Finset ℕ) : ℝ := ∑ T : StandardTableau n, plancherel T * if A ⊆ topRow T then 1 else 0

theorem plancherel_nonneg (T : StandardTableau n) : 0 ≤ plancherel T :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem topProb_nonneg (n : ℕ) (A : Finset ℕ) : 0 ≤ topProb n A :=
  sum_nonneg fun T _ => mul_nonneg (plancherel_nonneg T) (by split_ifs <;> norm_num)

/-- An expectation, conditioned on the shape. -/
theorem expectation_by_shape (X : StandardTableau n → ℝ) : ∑ T, plancherel T * X T =
    (∑ η ∈ tails n, tailCount n η * ∑ T : StandardTableau n with T.shape.tail = η, X T) / n ! := by
  rw [← sum_fiberwise_of_maps_to (t := tails n) fun T h => mem_image_of_mem _ h, sum_div]
  refine sum_congr rfl fun η _ => ?_
  rw [mul_sum, sum_div]
  refine sum_congr rfl fun T hT => ?_
  rw [← (mem_filter.1 hT).2, tailCount_eq_numTableaux, plancherel, div_mul_eq_mul_div]

theorem sum_plancherel (n : ℕ) : ∑ T : StandardTableau n, plancherel T = 1 := by
  have total := expectation_by_shape (n := n) fun _ => 1
  simp only [mul_one, sum_const, nsmul_eq_mul] at total
  rw [total, div_eq_one_iff_eq (mod_cast n.factorial_ne_zero), ← sum_tailCount_sq]
  simp [sq, tailCount]

theorem topProb_eq (n : ℕ) (A : Finset ℕ) :
    topProb n A = (∑ η ∈ tails n, (tailCount n η : ℝ) * topCount n η A) / n ! := by
  rw [topProb, expectation_by_shape]
  simp only [sum_boole, filter_filter, topCount]

/-- Without its largest entry, a random tableau is again a random tableau. -/
theorem sum_plancherel_init (S : StandardTableau n) :
    ∑ T : StandardTableau (n + 1) with T.init = S, plancherel T = plancherel S := by
  have branching : ∑ T : StandardTableau (n + 1) with T.init = S, T.shape.numTableaux =
      ∑ μ ∈ S.shape.above, μ.numTableaux := by
    refine sum_bij (fun T _ => T.shape) ?_ ?_ ?_ (fun _ _ => rfl) <;> simp only [mem_filter, mem_univ, true_and]
    · rintro T rfl
      exact mem_above.2 ⟨T.shape_init ▸ erase_le _ _, by simp⟩
    · rintro T rfl T' init shape
      refine StandardTableau.ext_init_last init.symm ?_
      refine T.shape.erase_injOn T.last_mem_corners (shape ▸ T'.last_mem_corners) ?_
      rw [← T.shape_init, shape, ← T'.shape_init, init]
    · intro μ hμ
      obtain ⟨c, corner, eq⟩ := exists_eq_erase (mem_above.1 hμ).1 (mem_above.1 hμ).2
      obtain ⟨T, shape, -, init⟩ := StandardTableau.exists_init_eq corner S eq.symm
      exact ⟨T, init, shape⟩
  simp only [plancherel]
  rw [← sum_div, ← Nat.cast_sum, branching, sum_above_numTableaux, S.card_shape, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_mul]
  exact mul_div_mul_left _ _ (Nat.cast_ne_zero.2 n.succ_ne_zero)

/-- So the probability of an event about the first `n` entries does not depend on the number of further entries. -/
theorem topProb_of_le {M : ℕ} (hA : ∀ i ∈ A, i < n) (h : n ≤ M) : topProb M A = topProb n A := by
  induction M, h using Nat.le_induction with
  | base => rfl
  | succ M h ih =>
    rw [← ih, topProb, ← sum_fiberwise univ StandardTableau.init]
    refine sum_congr rfl fun S _ => ?_
    rw [← sum_plancherel_init S, sum_mul]
    refine sum_congr rfl fun T hT => ?_
    simp only [← (mem_filter.1 hT).2, subset_topRow_init T fun i hi => (hA i hi).trans_le h]

end FregeModP.Overlap
