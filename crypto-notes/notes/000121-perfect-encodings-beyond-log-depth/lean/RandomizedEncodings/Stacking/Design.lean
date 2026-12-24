import Mathlib

/-!
# A weak design (Lemma 8.6)

We need many words of length `b` such that each agrees with most of the others in very few places. The paper takes a
random multiple of a subgroup. We take the list of words with the least total overlap: no word of it can be improved, so
each overlaps the others at most as much as a random word would.
-/

noncomputable section

namespace RandomizedEncodings

open Finset

/-- If a symmetric overlap has mean at most `c`, then in some list of `M` points each has total overlap at most `c M`
with the others. -/
theorem Stacking.exists_small_overlap {X : Type} [Fintype X] [Nonempty X] (w : X → X → ℕ) (c M : ℕ)
    (symm : ∀ x y, w x y = w y x) (mean : ∀ y, ∑ x, w x y ≤ c * Fintype.card X) :
    ∃ I : Fin M → X, ∀ i, ∑ j ∈ univ.erase i, w (I i) (I j) ≤ c * M := by
  obtain ⟨I, least⟩ := Finite.exists_min fun I : Fin M → X => ∑ i, ∑ j ∈ univ.erase i, w (I i) (I j)
  refine ⟨I, fun i => ?_⟩
  have total (x : X) : ∑ j, ∑ j' ∈ univ.erase j, w (Function.update I i x j) (Function.update I i x j') =
      2 * ∑ j ∈ univ.erase i, w x (I j) + ∑ j ∈ univ.erase i, ∑ j' ∈ (univ.erase j).erase i, w (I j) (I j') := by
    rw [← add_sum_erase _ _ (mem_univ i), two_mul, add_assoc]
    congr 1
    · exact sum_congr rfl fun j hj => by simp [ne_of_mem_erase hj]
    · rw [← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      have hji := ne_of_mem_erase hj
      rw [← add_sum_erase _ _ (mem_erase.2 ⟨hji.symm, mem_univ i⟩)]
      congr 1
      · simp [hji, symm (I j) x]
      · exact sum_congr rfl fun j' hj' => by simp [hji, ne_of_mem_erase hj']
  have best (x : X) : ∑ j ∈ univ.erase i, w (I i) (I j) ≤ ∑ j ∈ univ.erase i, w x (I j) := by
    have h := least (Function.update I i x)
    have h' := total (I i)
    rw [Function.update_eq_self] at h'
    rw [total, h'] at h
    omega
  refine Nat.le_of_mul_le_mul_left ?_ (Fintype.card_pos (α := X))
  calc Fintype.card X * ∑ j ∈ univ.erase i, w (I i) (I j)
      ≤ ∑ x, ∑ j ∈ univ.erase i, w x (I j) := card_nsmul_le_sum univ _ _ fun x _ => best x
    _ ≤ ∑ j, ∑ x, w x (I j) := by rw [sum_comm]; exact sum_le_sum_of_subset (subset_univ _)
    _ ≤ ∑ _j : Fin M, c * Fintype.card X := sum_le_sum fun j _ => mean (I j)
    _ = Fintype.card X * (c * M) := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; ring

/-- `(1 + 1 / 2b) ^ b ≤ 2`, by Bernoulli's inequality. -/
theorem Stacking.add_pow_le_two_mul (A : ℕ) {b : ℕ} (hb : 1 ≤ b) : (2 * A * b + A) ^ b ≤ 2 * (2 * A * b) ^ b := by
  have h := pow_add_mul_le_add_pow (a := (2 * A * b + A : ℤ)) (b := -A) (by positivity) (by ring_nf; positivity) b
  zify
  rw [add_neg_cancel_right] at h
  rw [← pow_sub_one_mul (by omega : b ≠ 0) (2 * A * b + A : ℤ)] at h ⊢
  linarith [show 0 ≤ (2 * A * b + A : ℤ) ^ (b - 1) * A by positivity]

/-- **Lemma 8.6**, with any base `A` for 2. There are `M` words of length `b` over `2 A b` letters such that, for each
of them, the mean over the others of `A ^ (number of agreements)` is at most about 2. -/
theorem exists_design (A b M : ℕ) (hA : 1 ≤ A) (hb : 1 ≤ b) : ∃ I : Fin M → Fin b → Fin (2 * A * b),
    ∀ i, ∑ i' ∈ univ.erase i, A ^ #{l | I i l = I i' l} ≤ 2 * M := by
  have : Nonempty (Fin (2 * A * b)) := ⟨⟨0, by positivity⟩⟩
  refine Stacking.exists_small_overlap (fun x y : Fin b → Fin (2 * A * b) => A ^ #{l | x l = y l}) 2 M
    (fun x y => by simp only [eq_comm]) fun y => ?_
  calc ∑ x : Fin b → Fin (2 * A * b), A ^ #{l | x l = y l}
      = ∏ l, ∑ g, if g = y l then A else 1 := by
        rw [Fintype.prod_sum]
        exact sum_congr rfl fun x _ => by rw [← prod_filter, prod_const]
    _ ≤ ∏ l, ∑ g, (1 + if g = y l then A else 0) :=
        prod_le_prod fun l _ => sum_le_sum fun g _ => by split_ifs <;> omega
    _ = (2 * A * b + A) ^ b := by simp [sum_add_distrib]
    _ ≤ 2 * Fintype.card (Fin b → Fin (2 * A * b)) := by simpa using Stacking.add_pow_le_two_mul A hb

end RandomizedEncodings
