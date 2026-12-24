import Mathlib
import Shared.LinearAlgebra.Sums

/-!
# There are few choices for the groups (Lemma 4.7)

The paper writes the orders of the cyclic factors in binary. We count by weights instead. If a product of cyclic groups
of order `q` weighs `1 / q³`, then all of them together weigh at most 2, and all `n`-tuples at most `2 ^ n`. Each tuple
that we count weighs at least `2 ^ (-3 B)`. This gives `2 ^ (3 B + n)` where the paper has `2 ^ (6 B + 2 n + 2)`.
-/

namespace LowDegreeSharing

open Finset

/-- The product of the cyclic groups of order `q + 2`, for `q` in the list. -/
abbrev CyclicProduct (l : List ℕ) : Type := ∀ j : Fin l.length, ZMod (l[j.1] + 2)

theorem card_cyclicProduct (l : List ℕ) : Nat.card (CyclicProduct l) = (l.map (· + 2)).prod := by
  simp only [Nat.card_pi, Nat.card_zmod, Fin.prod_univ_fun_getElem l (· + 2)]

/-- By the structure theorem, a finite abelian group is described by a list of numbers. -/
theorem exists_cyclicProduct (H : Type) [AddCommGroup H] [Finite H] : ∃ l, Nonempty (H ≃+ CyclicProduct l) := by
  obtain ⟨ι, _, order, large, ⟨iso⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' H
  let l := List.ofFn fun j => order ((Fintype.equivFin ι).symm j) - 2
  let position : ι ≃ Fin l.length := (Fintype.equivFin ι).trans (finCongr List.length_ofFn.symm)
  have listed (j : Fin l.length) : order (position.symm j) = l[j.1] + 2 := by
    rw [List.getElem_ofFn]
    exact (Nat.sub_add_cancel (large _)).symm
  let reorder := (RingEquiv.piCongrLeft' (fun i => ZMod (order i)) position).trans
    (.piCongrRight fun j => ZMod.ringEquivCongr (listed j))
  exact ⟨l, ⟨(iso.trans (DirectSum.addEquivProd _)).trans reorder.toAddEquiv⟩⟩

theorem sum_inverse_cubes_le (s : Finset ℕ) : ∑ q ∈ s, ((q + 2 : ℝ) ^ 3)⁻¹ ≤ 1 / 2 := by
  have tail := Real.sum_rpow_neg_le (p := 3) (s := s.map (addRightEmbedding 2)) (by norm_num) one_pos
    (forall_mem_map.2 fun q _ => q.one_lt_succ_succ)
  norm_num at tail
  exact tail

theorem sum_inverse_cube_orders_le (s : Finset (List ℕ)) : ∑ l ∈ s, ((Nat.card (CyclicProduct l) : ℝ) ^ 3)⁻¹ ≤ 2 := by
  set weight := fun l => ((Nat.card (CyclicProduct l) : ℝ) ^ 3)⁻¹
  have nonneg (l) : 0 ≤ weight l := inv_nonneg.2 (pow_nonneg (Nat.cast_nonneg _) 3)
  have nil : weight [] = 1 := by simp only [weight, card_cyclicProduct]; simp
  have cons (q : ℕ) (l) : weight (q :: l) = ((q + 2 : ℝ) ^ 3)⁻¹ * weight l := by
    simp only [weight, card_cyclicProduct, List.map_cons, List.prod_cons, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat,
      mul_pow, mul_inv]
  obtain ⟨k, short⟩ : ∃ k, ∀ l ∈ s, l.length < k := ⟨s.sup List.length + 1, fun l hl => Nat.lt_succ_of_le (le_sup hl)⟩
  induction k generalizing s with
  | zero => exact (sum_eq_zero fun l hl => absurd (short l hl) (Nat.not_lt_zero _)).trans_le zero_le_two
  | succ k ih =>
    let heads := s.image (·.headD 0)
    let tails := {l ∈ s.image List.tail | l.length < k}
    have cover : s ⊆ insert [] ((heads ×ˢ tails).image fun p => p.1 :: p.2)
      | [], _ => mem_insert_self _ _
      | q :: l, h => mem_insert_of_mem (mem_image.2 ⟨(q, l), mem_product.2 ⟨mem_image.2 ⟨_, h, rfl⟩,
          mem_filter.2 ⟨mem_image.2 ⟨_, h, rfl⟩, Nat.lt_of_succ_lt_succ (short _ h)⟩⟩, rfl⟩)
    refine (sum_le_sum_of_subset_of_nonneg cover fun l _ _ => nonneg l).trans ?_
    rw [sum_insert (by simp), sum_image fun a _ b _ h => Prod.ext_iff.2 (List.cons.inj h), sum_product, nil]
    simp only [cons, ← sum_mul_sum]
    have := mul_le_mul (sum_inverse_cubes_le heads) (ih tails fun l hl => (mem_filter.1 hl).2)
      (sum_nonneg fun l _ => nonneg l) (by norm_num)
    linarith

/-- **Lemma 4.7.** There are at most `2 ^ (3 B + n)` tuples of `n` products of cyclic groups whose orders multiply to at
most `2 ^ B`. -/
theorem card_groupTuples_le {n B : ℕ} (s : Finset (Fin n → List ℕ))
    (small : ∀ t ∈ s, Nat.card (∀ i, CyclicProduct (t i)) ≤ 2 ^ B) : #s ≤ 2 ^ (3 * B + n) := by
  set weight := fun l => ((Nat.card (CyclicProduct l) : ℝ) ^ 3)⁻¹
  have nonneg (l) : 0 ≤ weight l := inv_nonneg.2 (pow_nonneg (Nat.cast_nonneg _) 3)
  have total : #s • (((2 : ℝ) ^ B) ^ 3)⁻¹ ≤ 2 ^ n :=
    calc _ ≤ ∑ t ∈ s, ∏ i, weight (t i) := card_nsmul_le_sum _ _ _ fun t ht => by
          rw [prod_inv_distrib, prod_pow, ← Nat.cast_prod, ← Nat.card_pi]
          exact inv_anti₀ (pow_pos (Nat.cast_pos.2 Nat.card_pos) 3)
            (pow_le_pow_left₀ (Nat.cast_nonneg _) (mod_cast small t ht) 3)
      _ ≤ ∑ t ∈ Fintype.piFinset fun i => s.image (· i), ∏ i, weight (t i) :=
        sum_le_sum_of_subset_of_nonneg (fun t ht => Fintype.mem_piFinset.2 fun i => mem_image_of_mem _ ht)
          fun t _ _ => prod_nonneg fun i _ => nonneg _
      _ ≤ ∏ _i : Fin n, 2 := by
        rw [← prod_univ_sum]
        exact prod_le_prod₀ (fun i _ => sum_nonneg fun l _ => nonneg l) fun i _ => sum_inverse_cube_orders_le _
      _ = _ := by simp
  rw [nsmul_eq_mul, ← div_eq_mul_inv, div_le_iff₀' (by positivity), ← pow_mul', ← pow_add] at total
  exact_mod_cast total

end LowDegreeSharing
