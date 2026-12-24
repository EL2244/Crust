import Shared.LinearAlgebra.Rank

/-!
# The rank of an inclusion matrix (Theorem 2.2)

The paper quotes Wilson's formula. We prove it, over any field, by the method of Frankl and Bier.

The *slice* `k` consists of the subsets of size `k`. On it, a set `A` gives the function "contains `A`". The inclusion
matrix `W_{j,k}` sends this function on the slice `j` to a multiple of the same function on the slice `k`. A single family
of sets `A`, the *ballot sets*, gives a basis on every slice, and so it makes all inclusion matrices diagonal.
-/

noncomputable section

namespace ModThree

open Finset Matrix

variable {ι : Type} [DecidableEq ι] {K : Type} [Field K] {j k : ℕ}

/-- `A` has at most `min k (n - k)` elements. -/
abbrev Fits (n k : ℕ) (A : Finset ι) : Prop := #A ≤ k ∧ #A + k ≤ n

variable (K) in
/-- For each `k`, the members of `𝓑` that fit give a basis of the functions on the slice `k` of `U`. -/
structure IsBallotFamily (U : Finset ι) (𝓑 : Finset (Finset ι)) : Prop where
  subset : ∀ A ∈ 𝓑, A ⊆ U
  small : ∀ A ∈ 𝓑, 2 * #A ≤ #U
  card : ∀ k, #{A ∈ 𝓑 | Fits #U k A} = (#U).choose k
  independent : ∀ (k : ℕ) (c : Finset ι → K), (∀ A, c A ≠ 0 → A ∈ 𝓑 ∧ Fits #U k A) →
    (∀ T ⊆ U, #T = k → ∑ A ∈ T.powerset, c A = 0) → ∀ A, c A = 0

/-- When a new element arrives, it may join any ballot set that holds less than half of the old ones. -/
theorem IsBallotFamily.step {U : Finset ι} {𝓑 : Finset (Finset ι)} (old : IsBallotFamily K U 𝓑) {a : ι} (ha : a ∉ U) :
    IsBallotFamily K (insert a U) (𝓑 ∪ {A ∈ 𝓑 | 2 * #A < #U}.image (insert a)) := by
  have fresh (A) (hA : A ∈ 𝓑) : a ∉ A := fun h => ha (old.subset A hA h)
  have small := old.small
  have size := card_insert_of_notMem ha
  refine ⟨by have := old.subset; grind, by grind, fun k => ?_, fun k c support vanish => ?_⟩
  · -- The count is Pascal's rule.
    have count : #{A ∈ 𝓑 ∪ {A ∈ 𝓑 | 2 * #A < #U}.image (insert a) | Fits (#U + 1) k A} =
        #{A ∈ 𝓑 | Fits #U k A} + #{A ∈ 𝓑 | k ≠ 0 ∧ Fits #U (k - 1) A} := by
      simp only [card_filter]
      rw [sum_union (disjoint_left.2 (by grind)), sum_image fun A hA B hB eq => by
        rw [← erase_insert (fresh A (mem_filter.1 hA).1), eq, erase_insert (fresh B (mem_filter.1 hB).1)],
        sum_filter, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun A hA => ?_
      have := small A hA
      simp only [Fits, card_insert_of_notMem (fresh A hA)]
      split_ifs <;> omega
    rw [size, count]
    cases k with
    | zero => rw [old.card]; simp
    | succ k => simp only [k.succ_ne_zero, ne_eq, not_false_eq_true, true_and, old.card]; exact add_comm _ _
  · -- Write the combination as `g + xₐ h`. Then `g` vanishes on the slice `k` of `U`, and `g + h` on the slice `k - 1`.
    let g (A : Finset ι) := if a ∈ A then 0 else c A
    let h (A : Finset ι) := if a ∈ A then 0 else c (insert a A)
    have support_g (A) (ne : g A ≠ 0) : A ∈ 𝓑 ∧ Fits (#U + 1) k A := by have := support A; grind
    have support_h (A) (ne : h A ≠ 0) : A ∈ 𝓑 ∧ #A < k ∧ #A + k ≤ #U := by
      obtain ⟨out, ne⟩ := ite_ne_left_iff.1 ne
      obtain ⟨mem, fits⟩ := support _ ne.symm
      obtain ⟨B, hB, eq⟩ := mem_image.1 ((mem_union.1 mem).resolve_left fun mem => fresh _ mem (mem_insert_self a A))
      obtain rfl : B = A := by rw [← erase_insert out, ← eq, erase_insert (fresh B (mem_filter.1 hB).1)]
      rw [Fits, card_insert_of_notMem out] at fits
      exact ⟨(mem_filter.1 hB).1, by omega⟩
    have out {T A : Finset ι} (sub : T ⊆ U) (hA : A ∈ T.powerset) : a ∉ A := fun h => ha (sub (mem_powerset.1 hA h))
    have vanish_g (T) (sub : T ⊆ U) (card : #T = k) : ∑ A ∈ T.powerset, g A = 0 :=
      (sum_congr rfl fun A hA => ite_eq_right (out sub hA)).trans (vanish T (sub.trans (subset_insert a U)) card)
    have vanish_sum (pos : 0 < k) (T) (sub : T ⊆ U) (card : #T = k - 1) : ∑ A ∈ T.powerset, (g A + h A) = 0 := by
      have new : a ∉ T := fun h => ha (sub h)
      rw [← vanish (insert a T) (insert_subset_insert a sub) (by rw [card_insert_of_notMem new]; omega),
        sum_powerset_insert new, ← sum_add_distrib]
      exact sum_congr rfl fun A hA => by simp [g, h, out sub hA]
    suffices ∀ A, g A = 0 ∧ h A = 0 from fun A => by
      by_cases mem : a ∈ A
      · simpa [h, insert_erase mem] using (this (A.erase a)).2
      · simpa [g, mem] using (this A).1
    clear_value g h
    clear support vanish out fresh size
    have support_sum (A) (ne : g A + h A ≠ 0) : A ∈ 𝓑 ∧ #A + k ≤ #U + 1 := by
      by_cases zero : g A = 0
      · exact (support_h A (by simpa [zero] using ne)).imp_right (by omega)
      · exact (support_g A zero).imp_right And.right
    -- Begin with the larger of the two slices.
    by_cases low : 2 * k ≤ #U + 1
    · have zero_g := old.independent k g (by grind) vanish_g
      have zero_sum (pos : 0 < k) := old.independent (k - 1) (fun A => g A + h A) (by grind) (vanish_sum pos)
      grind
    · have zero_sum := old.independent (k - 1) (fun A => g A + h A)
        (fun A ne => by obtain ⟨mem, _⟩ := support_sum A ne; have := small A mem; exact ⟨mem, by omega⟩)
        (vanish_sum (by omega))
      have zero_g := old.independent k g (by grind) vanish_g
      grind

variable (K) in
theorem exists_ballotFamily (U : Finset ι) : ∃ 𝓑, IsBallotFamily K U 𝓑 := by
  induction U using Finset.induction_on with
  | empty =>
    refine ⟨{∅}, by simp, by simp, fun k => by cases k <;> simp [filter_singleton, Fits], fun k c support vanish A => ?_⟩
    by_contra ne
    obtain ⟨mem, -, fits⟩ := support A ne
    obtain rfl := mem_singleton.1 mem
    exact ne (by simpa using vanish ∅ le_rfl (by simp at fits; simp [fits]))
  | insert a U ha ih => exact ih.elim fun _ old => ⟨_, old.step ha⟩

variable [Fintype ι]

variable (ι K) in
/-- `W_{j,k}` has a column for each set `S` of size `j`, a row for each set `T` of size `k`, and a 1 where `S ⊆ T`. -/
def inclusionMatrix (j k : ℕ) : Matrix (Set.powersetCard ι k) (Set.powersetCard ι j) K :=
  of fun T S => if S.1 ⊆ T.1 then 1 else 0

variable (K) in
/-- The columns are the functions "contains `A`" on the slice `k`, for `A` in `𝓐`. -/
def containing (𝓐 : Finset (Finset ι)) (k : ℕ) : Matrix (Set.powersetCard ι k) 𝓐 K :=
  of fun T A => if A.1 ⊆ T.1 then 1 else 0

/-- `W_{j,k}` sends "contains `A`" to a multiple of "contains `A`". -/
theorem inclusionMatrix_mul_containing {𝓐 : Finset (Finset ι)} (small : ∀ A ∈ 𝓐, #A ≤ j) :
    inclusionMatrix ι K j k * containing K 𝓐 j =
      containing K 𝓐 k * diagonal fun A : 𝓐 => ((k - #A.1).choose (j - #A.1) : K) := by
  ext T A
  rw [mul_diagonal, Matrix.mul_apply]
  simp only [inclusionMatrix, containing, of_apply, mul_ite, mul_one, mul_zero, ← ite_and]
  split_ifs with sub
  · have between := card_filter_powersetCard_subset A.1 T.1 j sub (small _ A.2)
    rw [Set.powersetCard.card_eq] at between
    rw [← sum_subtype (powersetCard j univ) (by simp) fun S => if A.1 ⊆ S ∧ S ⊆ T.1 then (1 : K) else 0, sum_boole,
      ← between, one_mul]
    congr 2
    grind
  · exact (sum_eq_zero fun S _ => ite_eq_right fun h => sub (h.1.trans h.2)).trans (zero_mul _).symm

theorem IsBallotFamily.rank_containing {𝓐 𝓑 : Finset (Finset ι)} (ballot : IsBallotFamily K univ 𝓑)
    (fits : ∀ A ∈ 𝓐, A ∈ 𝓑 ∧ Fits (Fintype.card ι) k A) : (containing K 𝓐 k).rank = Fintype.card 𝓐 := by
  refine rank_eq_card_width_iff.2 fun c zero => funext fun A => ?_
  have := ballot.independent k (fun B => ∑ A : 𝓐, if A.1 = B then c A else 0) (fun B ne => ?_) (fun T _ card => ?_) A
  · simpa [← Subtype.ext_iff] using this
  · obtain ⟨A, -, ne⟩ := exists_ne_zero_of_sum_ne_zero ne
    exact (ite_ne_right_iff.1 ne).1 ▸ fits A A.2
  · rw [sum_comm]
    simpa [mulVec, dotProduct, containing] using congrFun zero ⟨T, card⟩

/-- `C(n, i) - C(n, i - 1)`, where `C(n, -1) = 0`. -/
def ballotNumber (n : ℕ) : ℕ → ℤ
  | 0 => 1
  | i + 1 => n.choose (i + 1) - n.choose i

omit [Fintype ι] [DecidableEq ι] in
theorem IsBallotFamily.card_of_size {U : Finset ι} {𝓑 : Finset (Finset ι)} (ballot : IsBallotFamily K U 𝓑) {i : ℕ}
    (le : 2 * i ≤ #U) : #{A ∈ 𝓑 | #A = i} = ballotNumber #U i := by
  cases i with
  | zero => rw [filter_congr (q := Fits #U 0) fun A _ => by omega, ballot.card]; simp [ballotNumber]
  | succ i =>
    have : #{A ∈ 𝓑 | #A = i + 1} + #{A ∈ 𝓑 | Fits #U i A} = #{A ∈ 𝓑 | Fits #U (i + 1) A} := by
      simp only [card_filter, ← sum_add_distrib]
      exact sum_congr rfl fun A _ => by split_ifs <;> omega
    rw [ballot.card, ballot.card] at this
    rw [ballotNumber]
    omega

/-- **Theorem 2.2 (Wilson).** For `j ≤ min k (n - k)`, the rank of `W_{j,k}` is the sum of `C(n, i) - C(n, i - 1)` over
the `i ≤ j` for which `C(k - i, j - i)` is not zero in the field. -/
theorem wilson [DecidableEq K] (le : j ≤ k) (room : j + k ≤ Fintype.card ι) : ((inclusionMatrix ι K j k).rank : ℤ) =
    ∑ i ∈ range (j + 1), if ((k - i).choose (j - i) : K) ≠ 0 then ballotNumber (Fintype.card ι) i else 0 := by
  obtain ⟨𝓑, ballot⟩ := exists_ballotFamily K (univ : Finset ι)
  let 𝓐 := {A ∈ 𝓑 | Fits (Fintype.card ι) j A}
  have basis : (containing K 𝓐 j).rank = Fintype.card (Set.powersetCard ι j) := by
    rw [ballot.rank_containing fun A => mem_filter.1, Fintype.card_coe, ← Nat.card_eq_fintype_card (α := Set.powersetCard ι j),
      Set.powersetCard.card, Nat.card_eq_fintype_card]
    exact ballot.card j
  have independent : (containing K 𝓐 k).rank = Fintype.card 𝓐 := ballot.rank_containing (by grind)
  rw [← rank_mul_eq_left_of_rank_eq _ basis, inclusionMatrix_mul_containing (by grind),
    rank_mul_eq_right_of_rank_eq independent, rank_diagonal, Fintype.card_subtype, card_filter,
    sum_coe_sort 𝓐 fun A => if ((k - #A).choose (j - #A) : K) ≠ 0 then 1 else 0,
    ← sum_fiberwise_of_maps_to' (t := range (j + 1)) (g := card) (by grind)
      fun i => if ((k - i).choose (j - i) : K) ≠ 0 then 1 else 0, Nat.cast_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [sum_const, show {A ∈ 𝓐 | #A = i} = {A ∈ 𝓑 | #A = i} by grind, ← card_univ,
    ← ballot.card_of_size (by rw [card_univ]; omega)]
  simp

/-- Taking complements transposes an inclusion matrix. -/
theorem rank_inclusionMatrix_compl {j' k' : ℕ} (hj : j + k' = Fintype.card ι) (hk : k + j' = Fintype.card ι) :
    (inclusionMatrix ι K j k).rank = (inclusionMatrix ι K j' k').rank := by
  rw [← rank_transpose, ← rank_submatrix (inclusionMatrix ι K j k)ᵀ (Set.powersetCard.compl hj) (Set.powersetCard.compl hk)]
  congr 1
  ext S T
  simp [inclusionMatrix]

end ModThree
