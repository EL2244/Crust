import Mathlib

/-!
# Summing over tuples of positions

A difference of order `k` assigns a position to each of `k` labels. The labels at one position form a block. One query can
open one new block, and so a sum over all tuples grows like the `k`-th power of the number of queries. The paper treats
distinct positions first and repeated positions afterwards (Step 5 of Lemma 10.6). Here one recursion covers both.
-/

noncomputable section
namespace CollisionMemory.Moments
open Finset Function
variable {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]

/-- The labels that `J` sends to `j`. -/
def block (J : ι → X) (j : X) : Finset ι := univ.filter fun i => J i = j

/-- The number of ways to choose one label from each nonempty block. -/
def choices (B : X → Finset ι) : ℝ := ∏ j, ((max 1 (B j).card : ℕ) : ℝ)

/-- The blocks of an assignment that may leave some labels out. -/
def blocks (J : ι → Option X) (j : X) : Finset ι := block J (some j)

/-- The labels that it uses. -/
def labels (J : ι → Option X) : Finset ι := univ.filter fun i => J i ≠ none

/-- The assignment without the block at `j`. -/
def drop (j : X) (J : ι → Option X) (i : ι) : Option X := if J i = some j then none else J i

/-- The sum of `w` over the assignments of the labels in `A`, with a label chosen in each block. -/
def total (w : (X → Finset ι) → ℝ) (A : Finset ι) : ℝ :=
  ∑ J ∈ univ.filter fun J : ι → Option X => labels J = A, choices (blocks J) * w (blocks J)

omit [Fintype ι] [DecidableEq ι] [DecidableEq X] in
theorem one_le_choices (B : X → Finset ι) : 1 ≤ choices B :=
  one_le_prod₀ fun _ _ => Nat.one_le_cast.2 (le_max_left _ _)

omit [Fintype ι] [DecidableEq ι] in
theorem choices_eq (B : X → Finset ι) {j : X} (h : B j ≠ ∅) : choices B = (B j).card * choices (update B j ∅) := by
  rw [choices, choices, ← mul_prod_erase _ _ (mem_univ j), ← mul_prod_erase _ _ (mem_univ j), update_self,
    max_eq_right (card_pos.2 (nonempty_iff_ne_empty.2 h)), card_empty, max_eq_left zero_le_one, Nat.cast_one, one_mul]
  exact congrArg _ (prod_congr rfl fun i hi => by rw [update_of_ne (ne_of_mem_erase hi)])

omit [DecidableEq ι] [Fintype X] in
theorem blocks_drop (j : X) (J : ι → Option X) : blocks (drop j J) = update (blocks J) j ∅ := by
  ext l i
  by_cases h : l = j
  · subst h
    simp [blocks, block, drop]
  · simp only [update_of_ne h, blocks, block, drop, mem_filter, mem_univ, true_and]
    grind

omit [Fintype X] in
theorem labels_drop (j : X) (J : ι → Option X) : labels (drop j J) = labels J \ blocks J j := by
  ext i
  simp only [labels, blocks, block, drop, mem_filter, mem_univ, true_and, mem_sdiff]
  grind

omit [Fintype X] in
theorem card_labels_drop (j : X) (J : ι → Option X) : (labels (drop j J)).card + (blocks J j).card = (labels J).card := by
  rw [labels_drop]
  exact card_sdiff_add_card_eq_card fun i => by simp +contextual [labels, blocks, block]

theorem mul_le_pow {z : ℝ} (two_le : 2 ≤ z) {n : ℕ} (pos : 1 ≤ n) : n * z ≤ z ^ n := by
  induction n, pos using Nat.le_induction with
  | base => simp
  | succ n pos ih =>
    have one : z ≤ n * z := le_mul_of_one_le_left (by linarith) (Nat.one_le_cast.2 pos)
    have double := mul_le_mul_of_nonneg_left two_le (pow_nonneg (zero_le_two.trans two_le) n)
    rw [pow_succ, Nat.cast_succ]
    linarith

/-- An assignment of the labels in `A` is determined by what is left of it without the block at `j`. -/
theorem total_open_le {w : (X → Finset ι) → ℝ} (nonneg : ∀ B, 0 ≤ w B) {z : ℝ} (two_le : 2 ≤ z) (j : X) (A : Finset ι) :
    total (fun B => w B + if B j = ∅ then 0 else z * w (update B j ∅)) A ≤
      ∑ A' ∈ A.powerset, total w A' * z ^ (A.card - A'.card) := by
  let term (J : ι → Option X) := choices (blocks J) * w (blocks J) * z ^ (A.card - (labels J).card)
  let full := univ.filter fun J : ι → Option X => labels J = A
  let opened := full.filter fun J => blocks J j ≠ ∅
  have weight_nonneg (B : X → Finset ι) := mul_nonneg (zero_le_one.trans (one_le_choices B)) (nonneg B)
  have mem {J} (h : J ∈ opened) : labels J = A ∧ blocks J j ≠ ∅ := by simpa [opened, full] using h
  have size {J} (h : J ∈ opened) : 1 ≤ (blocks J j).card := card_pos.2 (nonempty_iff_ne_empty.2 (mem h).2)
  have injective : ∀ J ∈ opened, ∀ J' ∈ opened, drop j J = drop j J' → J = J' := fun J h J' h' eq => funext fun i => by
    have same := Finset.ext_iff.1 ((mem h).1.trans (mem h').1.symm) i
    have dropped := congrFun eq i
    simp only [labels, mem_filter, mem_univ, true_and, drop] at same dropped
    clear * - same dropped
    grind
  have disjoint : Disjoint full (opened.image (drop j)) := disjoint_right.2 fun _ image h' => by
    obtain ⟨J, h, rfl⟩ := mem_image.1 image
    have fewer := card_labels_drop j J
    rw [(mem_filter.1 h').2, (mem h).1] at fewer
    have := size h
    omega
  calc _ ≤ ∑ J ∈ full, term J + ∑ J ∈ opened, term (drop j J) := by
        rw [sum_filter (s := full), ← sum_add_distrib]
        refine sum_le_sum fun J hJ => ?_
        rw [mul_add]
        refine add_le_add (by simp [term, (mem_filter.1 hJ).2]) ?_
        by_cases empty : blocks J j = ∅
        · simp [empty]
        have fewer := card_labels_drop j J
        rw [(mem_filter.1 hJ).2] at fewer
        rw [ite_eq_right empty, ite_eq_left empty, choices_eq _ empty]
        simp only [term, blocks_drop, ← fewer, Nat.add_sub_cancel_left]
        exact le_of_eq_of_le (by ring)
          (mul_le_mul_of_nonneg_left (mul_le_pow two_le (size (mem_filter.2 ⟨hJ, empty⟩))) (weight_nonneg _))
    _ = ∑ J ∈ full ∪ opened.image (drop j), term J := by rw [sum_union disjoint, sum_image injective]
    _ ≤ ∑ J ∈ univ.filter fun J : ι → Option X => labels J ∈ A.powerset, term J := by
        refine sum_le_sum_of_subset_of_nonneg (fun J hJ => mem_filter.2 ⟨mem_univ _, mem_powerset.2 ?_⟩)
          fun J _ _ => mul_nonneg (weight_nonneg _) (pow_nonneg (zero_le_two.trans two_le) _)
        rcases mem_union.1 hJ with h | h
        · exact (mem_filter.1 h).2.le
        · obtain ⟨J', h', rfl⟩ := mem_image.1 h
          rw [labels_drop, (mem h').1]
          exact sdiff_subset
    _ = _ := by
        rw [← sum_fiberwise_eq_sum_filter]
        refine sum_congr rfl fun A' _ => ?_
        rw [total, sum_mul]
        exact sum_congr rfl fun J hJ => by simp only [term, (mem_filter.1 hJ).2]

theorem total_start_le {w : (X → Finset ι) → ℝ} (start : ∀ B, w B = ∏ j, if B j = ∅ then 1 else 0) (A : Finset ι) :
    total w A ≤ 0 ^ A.card := by
  rw [total, sum_filter, sum_eq_single fun _ => none]
  · split_ifs with h
    · simp [← h, start, labels, choices, blocks, block]
    · exact pow_nonneg le_rfl _
  · intro J _ ne
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ne
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 hi
    rw [start, prod_eq_zero (mem_univ j) (ite_eq_right (ne_empty_of_mem (a := i) (by simp [blocks, block, hj]))), mul_zero, ite_self]
  · simp

/-- Let `share t j B` be the part of a quantity that asks for position `j` in query `t`. If a query adds at most `z` times that
part when it opens a block at `j`, then the sum over all tuples is at most `(zt)^k`. -/
theorem sum_tuples_le {W : ℕ → (X → Finset ι) → ℝ} {share : ℕ → X → (X → Finset ι) → ℝ} {γ z : ℝ} (γ_nonneg : 0 ≤ γ)
    (two_le : 2 ≤ z) (nonneg : ∀ t j B, 0 ≤ share t j B) (sum_share : ∀ t B, W t B = ∑ j, share t j B)
    (start : ∀ B, W 0 B = ∏ j, if B j = ∅ then 1 else 0)
    (step : ∀ t B, W (t + 1) B ≤ γ * ∑ j, (share t j B + if B j = ∅ then 0 else z * share t j (update B j ∅))) (t : ℕ) :
    ∑ J : ι → X, choices (block J) * W t (block J) ≤ γ ^ t * (z * t) ^ Fintype.card ι := by
  have total_sum (w : X → (X → Finset ι) → ℝ) (A : Finset ι) : total (fun B => ∑ j, w j B) A = ∑ j, total (w j) A := by
    simp only [total, mul_sum]
    exact sum_comm
  have all (A : Finset ι) : total (W t) A ≤ γ ^ t * (z * t) ^ A.card := by
    induction t generalizing A with
    | zero => simpa using total_start_le start A
    | succ t ih => calc
      _ ≤ γ * ∑ j, total (fun B => share t j B + if B j = ∅ then 0 else z * share t j (update B j ∅)) A := by
        rw [← total_sum, total, total, mul_sum]
        exact sum_le_sum fun J _ =>
          (mul_le_mul_of_nonneg_left (step t _) (zero_le_one.trans (one_le_choices _))).trans_eq (mul_left_comm _ _ _)
      _ ≤ γ * ∑ j, ∑ A' ∈ A.powerset, total (share t j) A' * z ^ (A.card - A'.card) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => total_open_le (nonneg t j) two_le j A) γ_nonneg
      _ ≤ γ * ∑ A' ∈ A.powerset, γ ^ t * ((z * t) ^ A'.card * z ^ (A.card - A'.card)) := by
        rw [sum_comm]
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun A' _ => ?_) γ_nonneg
        rw [← sum_mul, ← total_sum, ← funext (sum_share t), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (ih A') (pow_nonneg (zero_le_two.trans two_le) _)
      _ = _ := by rw [← mul_sum, sum_pow_mul_eq_add_pow, Nat.cast_succ, mul_add_one, ← mul_assoc, ← pow_succ']
  refine le_of_eq_of_le ?_ (all univ)
  refine sum_bij (fun J _ i => some (J i)) (fun J _ => by simp [labels])
    (fun J _ J' _ h => funext fun i => Option.some.inj (congrFun h i)) (fun J hJ => ?_) fun J _ => ?_
  · have used (i : ι) : ∃ j, some j = J i :=
      Option.ne_none_iff_exists.1 (mem_filter.1 (show i ∈ labels J from (mem_filter.1 hJ).2 ▸ mem_univ i)).2
    choose J' h using used
    exact ⟨J', mem_univ _, funext h⟩
  · rw [show blocks (fun i => some (J i)) = block J from funext fun j => by simp [blocks, block]]

end CollisionMemory.Moments
