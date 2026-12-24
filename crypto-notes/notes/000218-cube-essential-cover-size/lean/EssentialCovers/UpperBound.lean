import EssentialCovers.Basic
import EssentialCovers.Background

/-!
# The upper bound (Section 1)

The construction has one hyperplane for each pair of bits, and one for the sum. We treat even and odd `n` together, by giving a bit
that is left over the constant `0` as its partner.
-/

open Finset

namespace EssentialCovers

variable {K : Type*} [Field K] {n j k : ℕ} {y : Fin n → K}

/-! ## The equations, pair by pair -/

/-- The coordinates of `y`, followed by zeros. -/
def pad (y : Fin n → K) (i : ℕ) : K := if h : i < n then y ⟨i, h⟩ else 0

theorem pad_eq_zero_or_one (vertex : y ∈ cube K n) (i : ℕ) : pad y i = 0 ∨ pad y i = 1 := by
  unfold pad
  split_ifs
  exacts [vertex _, .inl rfl]

theorem pad_eq_sum (y : Fin n → K) (k : ℕ) : pad y k = ∑ i : Fin n, if i.val = k then y i else 0 := by
  unfold pad
  split_ifs with h
  · rw [Fintype.sum_eq_single ⟨k, h⟩ fun i hi => ite_eq_right fun same => hi (Fin.ext same), ite_eq_left rfl]
  · exact (sum_eq_zero fun i _ => ite_eq_right (by omega)).symm

theorem holds_pairEquation : (pairEquation k).Holds y ↔ pad y (2 * k) = pad y (2 * k + 1) := by
  have lhs : ∑ i, (pairEquation k).coeff i * y i = pad y (2 * k) - pad y (2 * k + 1) := by
    simp only [pairEquation, pad_eq_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by split_ifs <;> first | omega | simp
  rw [Equation.Holds, lhs]
  exact sub_eq_zero

theorem sum_eq_sum_pairs (y : Fin n → K) : ∑ i, y i = ∑ k ∈ range ((n + 1) / 2), (pad y (2 * k) + pad y (2 * k + 1)) := by
  rw [← sum_range_two_mul, sum_fin_eq_sum_range]
  exact sum_subset (range_mono (by omega)) fun i _ hi => dite_eq_right (mt mem_range.2 hi)

theorem forall_mem_pairing {P : Equation K n → Prop} :
    (∀ e ∈ pairing K n, P e) ↔ P (sumEquation ((n + 1) / 2 : ℕ)) ∧ ∀ k < (n + 1) / 2, P (pairEquation k) := by
  simp [pairing]

/-! ## They cover the cube -/

/-- If the two bits of each pair differ, then each pair contains exactly one `1`, and the sum is the number of pairs. -/
theorem isCover_pairing : IsCover (pairing K n) := by
  by_contra uncovered
  obtain ⟨y, vertex, missed⟩ := not_isCover_iff.1 uncovered
  obtain ⟨sum_ne, pairs_ne⟩ := forall_mem_pairing.1 missed
  have exactly_one (k) (hk : k ∈ range ((n + 1) / 2)) : pad y (2 * k) + pad y (2 * k + 1) = 1 := by
    have differ := holds_pairEquation.not.1 (pairs_ne k (mem_range.1 hk))
    obtain h | h := pad_eq_zero_or_one vertex (2 * k) <;> obtain h' | h' := pad_eq_zero_or_one vertex (2 * k + 1) <;>
      simp [h, h'] at differ ⊢
  exact sum_ne (by rw [holds_sumEquation, sum_eq_sum_pairs, sum_congr rfl exactly_one]; simp)

/-! ## Each has a vertex to itself -/

variable (K n) in
/-- The vertex `(1, 0, 1, 0, …)`, with its `j`th pair changed to `(0, 0)` if there is such a pair. -/
def alternating (j : ℕ) : Fin n → K := fun i => if i.val % 2 = 0 ∧ i.val ≠ 2 * j then 1 else 0

theorem pad_alternating_even (hk : k < (n + 1) / 2) : pad (alternating K n j) (2 * k) = 1 - if k = j then 1 else 0 := by
  by_cases h : k = j <;> simp [pad, alternating, h] <;> omega

theorem pad_alternating_odd : pad (alternating K n j) (2 * k + 1) = 0 := by simp [pad, alternating]

theorem pairEquation_alternating (hk : k < (n + 1) / 2) : (pairEquation k).Holds (alternating K n j) ↔ k = j := by
  rw [holds_pairEquation, pad_alternating_even hk, pad_alternating_odd]
  by_cases h : k = j <;> simp [h]

theorem sumEquation_alternating : (sumEquation (((n + 1) / 2 : ℕ) : K)).Holds (alternating K n j) ↔ (n + 1) / 2 ≤ j := by
  simp only [holds_sumEquation, sum_eq_sum_pairs, pad_alternating_odd, add_zero]
  rw [sum_congr rfl fun k hk => pad_alternating_even (mem_range.1 hk), sum_sub_distrib]
  simp

/-- The vertex `(1, 0, 1, 0, …)` lies only on the hyperplane for the sum, and with its `j`th pair changed it lies only on the
hyperplane for that pair. -/
theorem irredundant_pairing : ∀ D ⊂ pairing K n, ¬ IsCover D := by
  refine irredundant_of_own_vertices ?_
  simp only [forall_mem_pairing]
  refine ⟨⟨alternating K n ((n + 1) / 2), indicator_mem_cube _, fun _ => trivial, fun k hk h => ?_⟩,
    fun j hj => ⟨alternating K n j, indicator_mem_cube _, fun h => ?_, fun k hk h => ?_⟩⟩
  · exact absurd ((pairEquation_alternating hk).1 h) hk.ne
  · exact absurd (sumEquation_alternating.1 h) hj.not_ge
  · rw [(pairEquation_alternating hk).1 h]

/-! ## The construction is an essential cover of size `⌈n/2⌉ + 1` -/

theorem isEssentialCover_pairing (hn : 1 ≤ n) : IsEssentialCover (pairing K n) where
  hyperplanes := forall_mem_pairing.2 ⟨⟨⟨0, hn⟩, one_ne_zero⟩, fun k hk => ⟨⟨2 * k, by omega⟩, by simp [pairEquation]⟩⟩
  isCover := isCover_pairing
  irredundant := irredundant_pairing
  every_variable _ := ⟨sumEquation _, mem_insert_self _ _, one_ne_zero⟩

/-- The same vertices show that the equations are all different. -/
theorem card_pairing : #(pairing K n) = ⌈(n : ℚ) / 2⌉₊ + 1 := by
  have own {k} (hk : k ∈ range ((n + 1) / 2)) : (pairEquation k).Holds (alternating K n k) :=
    (pairEquation_alternating (mem_range.1 hk)).2 rfl
  rw [pairing, card_insert_of_notMem, card_image_of_injOn, card_range, ceil_half]
  · exact fun k hk j hj same => (pairEquation_alternating (K := K) (mem_range.1 hk)).1 (same ▸ own hj)
  · intro h
    obtain ⟨k, hk, same⟩ := mem_image.1 h
    exact (mem_range.1 hk).not_ge ((sumEquation_alternating (K := K)).1 (same ▸ own hk))

end EssentialCovers
