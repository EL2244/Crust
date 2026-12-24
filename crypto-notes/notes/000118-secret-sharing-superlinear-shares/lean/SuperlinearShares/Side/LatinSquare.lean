import SuperlinearShares.Basic.Step
import SuperlinearShares.Selectors.Embedding

/-!
# The Latin square alone

Proposition 10.2. Steps of one secret's length already give a quadratic bound.
-/

namespace SuperlinearShares

open Finset Party

theorem latinSquare_entropy {m : ℕ} [NeZero m] {K : Type} {σ : Scheme (Party m m) K} {η₁ η₂ : ℝ}
    (h : σ.IsNearlyPerfectFor (latinSquare m) η₁ η₂) :
    m ^ 2 * ((1 - η₁ - 2 * η₂) * σ.secretEntropy) ≤ ∑ a, (σ.shareEntropy (p a) + σ.shareEntropy (q a)) := by
  let H := σ.entropyGiven σ.secret
  let first (r : ℕ) : Finset (Party m m) := (firstPlaces r).image y
  let next (A : Finset (Party m m)) (r : ℕ) : ℝ := H.joint (first (r + 1) ∪ A) - H.joint (first r ∪ A)
  have next_eq (A) (r : Fin m) : next A r = H.cond (y r) (first r ∪ A) := by
    have : (firstPlaces (r + 1) : Finset (Fin m)) = insert r (firstPlaces r) := by
      ext j
      simp only [mem_firstPlaces, mem_insert, Fin.ext_iff]
      omega
    simp only [next, first, this, image_insert, insert_union, Polymatroid.cond]
  -- The parties `y (a + b)` and `p a` complete `Q - q_b` together but not individually.
  have step (a b : Fin m) : (1 - η₁ - 2 * η₂) * σ.secretEntropy ≤
      next (allQBut b) (a + b).val - next (insert (p a) allQ) (a + b).val := by
    rw [next_eq, next_eq]
    refine (h.step (v := y (a + b)) (w := p a) (F := first (a + b).val ∪ allQBut b) ?_ ?_ ⟨a, b, ?_⟩).trans
      (sub_le_sub_left (H.cond_anti _ ?_) _)
    · simp [latinSquare, coalition_subset_iff, first, allQBut]
    · rintro ⟨a', b', sub⟩
      obtain ⟨hp, hq, hy⟩ := coalition_subset_iff.1 sub
      obtain rfl : a' = a := by simpa [first, allQBut] using hp
      obtain rfl : b = b' := by simpa [first, allQBut] using hq b
      simp [first, allQBut] at hy
    · simp [coalition_subset_iff, first, allQBut]
    · rw [← union_insert]
      exact union_subset_union_right (selectors_subset a b)
  have selector (a : Fin m) : ∑ r ∈ range m, next (allQBut a) r - ∑ r ∈ range m, next (insert (p a) allQ) r ≤
      σ.shareEntropy (p a) + σ.shareEntropy (q a) := by
    have chain (A) : ∑ r ∈ range m, next A r = H.joint (first m ∪ A) - H.joint A :=
      (sum_range_sub (fun r => H.joint (first r ∪ A)) m).trans (by simp [first, firstPlaces])
    have hp : H.cond (p a) (insert (q a) (allQBut a)) ≤ _ := σ.cond_le_shareEntropy _ _ _
    have hq : H.cond (q a) (allQBut a) ≤ _ := σ.cond_le_shareEntropy _ _ _
    have hp' := H.cond_nonneg (p a) (insert (q a) (first m ∪ allQBut a))
    have hq' := H.cond_nonneg (q a) (first m ∪ allQBut a)
    rw [chain, chain, ← insert_allQBut a, union_insert, union_insert]
    simp only [Polymatroid.cond] at hp hq hp' hq'
    linarith
  calc _ = ∑ _a : Fin m, ∑ _b : Fin m, (1 - η₁ - 2 * η₂) * σ.secretEntropy := by simp [sq, mul_assoc]
    _ ≤ _ := sum_le_sum fun a _ => sum_le_sum fun b _ => step a b
    _ = ∑ a, (∑ r ∈ range m, next (allQBut a) r - ∑ r ∈ range m, next (insert (p a) allQ) r) := by
        simp only [sum_sub_distrib]
        rw [sum_comm]
        exact congrArg₂ _ (sum_congr rfl fun b _ => sum_column b _) (sum_congr rfl fun a _ => sum_row a _)
    _ ≤ _ := sum_le_sum fun a _ => selector a

/-- **Proposition 10.2.** -/
theorem latin_square_bound : LatinSquareBound := by
  intro m pos
  have : NeZero m := ⟨pos.ne'⟩
  have bound (K) (σ : Scheme (Party m m) K) (perfect : σ.IsPerfectFor (latinSquare m)) :
      m ^ 2 * σ.secretEntropy ≤ ∑ a, (σ.shareEntropy (p a) + σ.shareEntropy (q a)) := by
    simpa using latinSquare_entropy perfect.nearly
  obtain ⟨total, largest⟩ := AccessStructure.le_ratios (Γ := latinSquare m) (c := m ^ 2)
    ⟨Sum.map id .inl, Function.injective_id.sumMap Sum.inl_injective⟩ fun K σ perfect =>
      (bound K σ perfect).trans_eq (by rw [Fintype.sum_sum_type, sum_add_distrib]; rfl)
  refine ⟨bound, total, le_trans (le_of_eq ?_) largest⟩
  have : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 pos.ne'
  rw [Fintype.card_sum, Fintype.card_fin, Nat.cast_add, ← two_mul]
  field_simp

end SuperlinearShares
