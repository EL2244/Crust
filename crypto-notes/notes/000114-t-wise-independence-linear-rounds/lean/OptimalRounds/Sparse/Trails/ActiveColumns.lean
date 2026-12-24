import OptimalRounds.Sparse.ColumnGraph

/-!
# The number of active columns cannot stay small

A trail is recorded here only by its sets of active words. An active column needs five active words, counting both of
its sides. By (Local-sparsity), a small set of columns has little more than one word for each column. The two facts give
`13 vⱼ ≤ 6 (vⱼ₋₁ + vⱼ₊₁)` for the numbers of active columns in successive rounds, which is inequality (12.2). Such a
sequence grows like a power of `3 / 2`, forwards or backwards in time.
-/

noncomputable section

open Finset

namespace OptimalRounds.Sparse

/-- A sequence of positive integers that satisfies (12.2) has grown exponentially at one of its two ends, as seen from
the step between `j` and `j + 1`. The difference `3 vᵢ₊₁ - 2 vᵢ` grows by `3 / 2` with each step forwards, and
`3 vᵢ - 2 vᵢ₊₁` with each step backwards. One of the two is positive. -/
theorem grows_at_one_end {v : ℕ → ℕ} {j l : ℕ} (pos : 1 ≤ v j)
    (convex : ∀ i < j + l, 13 * v (i + 1) ≤ 6 * (v i + v (i + 2))) :
    (3 / 2 : ℝ) ^ j ≤ 3 * v 0 ∨ (3 / 2 : ℝ) ^ l ≤ 3 * v (j + l + 1) := by
  have convex' (i) (hi : i < j + l) : (13 : ℝ) * v (i + 1) ≤ 6 * (v i + v (i + 1 + 1)) := by exact_mod_cast convex i hi
  obtain falls | rises : 2 * v (j + 1) + 1 ≤ 3 * v j ∨ 2 * v j + 1 ≤ 3 * v (j + 1) := by omega
  · have backwards (n : ℕ) : ∀ i, i + n = j → (3 / 2 : ℝ) ^ n ≤ 3 * v i - 2 * v (i + 1) := by
      induction n with
      | zero => rintro i rfl; rw [pow_zero, le_sub_iff_add_le']; exact_mod_cast falls
      | succ n ih => intro i hi; rw [pow_succ]; linarith [ih (i + 1) (by omega), convex' i (by omega)]
    exact .inl ((backwards j 0 (zero_add j)).trans (sub_le_self _ (by positivity)))
  · have forwards (n : ℕ) : n ≤ l → (3 / 2 : ℝ) ^ n ≤ 3 * v (j + n + 1) - 2 * v (j + n) := by
      induction n with
      | zero => intro _; rw [pow_zero, le_sub_iff_add_le']; exact_mod_cast rises
      | succ n ih => intro hn; rw [pow_succ, ← add_assoc]; linarith [ih (by omega), convex' (j + n) (by omega)]
    exact .inr ((forwards l le_rfl).trans (sub_le_self _ (by positivity)))

namespace ColumnGraph

variable {Pos : Type} [Fintype Pos] {m a : ℕ} (H : ColumnGraph Pos m a)

/-- A round can take the active words `A` to the active words `B` without violating the branch number `a + 1`: counting
both sides, a column has either no active words or more than `a`. -/
def Branches (A B : Finset Pos) : Prop :=
  ∀ c, #{i ∈ A | H.input i = c} + #{i ∈ B | H.output i = c} = 0 ∨
    a < #{i ∈ A | H.input i = c} + #{i ∈ B | H.output i = c}

variable {H} {A B : Finset Pos}

theorem Branches.reverse (step : H.Branches A B) : H.reverse.Branches B A := fun c => by
  rw [add_comm]
  exact step c

/-- A column that is active on one side is active on the other. -/
theorem Branches.image_subset (step : H.Branches A B) : A.image H.input ⊆ B.image H.output := by
  refine image_subset_iff.2 fun i hi => ?_
  have active : 0 < #{j ∈ A | H.input j = H.input i} := Finset.card_pos.2 ⟨i, by simpa⟩
  have size : #{j ∈ A | H.input j = H.input i} ≤ a :=
    (card_le_card (filter_subset_filter _ (subset_univ A))).trans (H.card_input _).le
  obtain ⟨j, hj⟩ := Finset.card_pos.1 (by have := step (H.input i); omega : 0 < #{j ∈ B | H.output j = H.input i})
  exact mem_image.2 ⟨j, mem_filter.1 hj⟩

theorem Branches.image_eq (step : H.Branches A B) : B.image H.output = A.image H.input :=
  Subset.antisymm step.reverse.image_subset step.image_subset

theorem Branches.nonempty (step : H.Branches A B) (active : A.Nonempty) : B.Nonempty :=
  image_nonempty.1 (step.image_eq ▸ active.image H.input)

theorem Branches.mul_card_le (step : H.Branches A B) : (a + 1) * #(A.image H.input) ≤ #A + #B := by
  rw [card_eq_sum_card_image H.input A, card_eq_sum_card_image H.output B, step.image_eq, ← sum_add_distrib, mul_comm,
    ← smul_eq_mul, ← sum_const]
  refine sum_le_sum (forall_mem_image.2 fun i hi => ?_)
  have active : 0 < #{j ∈ A | H.input j = H.input i} := Finset.card_pos.2 ⟨i, by simpa⟩
  have := step (H.input i)
  omega

/-- The active words are edges between the active columns of two successive rounds. -/
theorem LocalSparsity.card_le {Γ : ℕ} (sparse : H.LocalSparsity Γ) (A : Finset Pos)
    (small : Γ * (#(A.image H.input) + #(A.image H.output)) ≤ m) :
    5 * #A ≤ 6 * (#(A.image H.input) + #(A.image H.output)) := by
  refine le_trans (Nat.mul_le_mul_left 5 (card_le_card fun i hi => ?_)) (sparse _ _ small)
  exact mem_filter.2 ⟨mem_univ i, mem_image_of_mem _ hi, mem_image_of_mem _ hi⟩

/-- **A narrow trail grows.** Suppose that no round of a trail has more than `m / (2 Γ)` active columns. If it has
`j + l + 2` rounds, then the first has about `(3 / 2) ^ j` active columns or the last has about `(3 / 2) ^ l`. -/
theorem LocalSparsity.trail_grows {Γ j l : ℕ} (sparse : H.LocalSparsity Γ) (ha : 4 ≤ a) {A : ℕ → Finset Pos}
    (start : (A 0).Nonempty) (step : ∀ i < j + l + 2, H.Branches (A i) (A (i + 1)))
    (narrow : ∀ i < j + l + 2, 2 * Γ * #((A i).image H.input) ≤ m) :
    (3 / 2 : ℝ) ^ j ≤ 3 * #((A 0).image H.input) ∨ (3 / 2 : ℝ) ^ l ≤ 3 * #((A (j + l + 1)).image H.input) := by
  have active (i : ℕ) (hi : i ≤ j) : (A i).Nonempty := by
    induction i with
    | zero => exact start
    | succ i ih => exact (step i (by omega)).nonempty (ih (by omega))
  have few_words (i : ℕ) (hi : i ≤ j + l) :
      5 * #(A (i + 1)) ≤ 6 * (#((A (i + 1)).image H.input) + #((A i).image H.input)) := by
    have bound := sparse.card_le (A (i + 1))
    rw [(step i (by omega)).image_eq] at bound
    exact bound (by linarith [narrow i (by omega), narrow (i + 1) (by omega)])
  refine grows_at_one_end (v := fun i => #((A i).image H.input)) ((active j le_rfl).image _).card_pos fun i hi => ?_
  have many_words := (Nat.mul_le_mul_right _ (by omega : 5 ≤ a + 1)).trans (step (i + 1) (by omega)).mul_card_le
  linarith [few_words i (by omega), few_words (i + 1) (by omega)]

end ColumnGraph

end OptimalRounds.Sparse
