import ArbitraryGates.Moves.Tools

/-! # Ranks in a stable sort

The ranks are the only way to number the places in the order of their keys, with equal keys in the order of their
places. -/

noncomputable section
namespace ArbitraryGates
open Complexity Finset Function Superlinear
set_option synthInstance.maxSize 4096
variable {b d : ℕ} {key : Word b → ℕ} {i j : Word b}

theorem rank_lt (key : Word b → ℕ) (i : Word b) : rank key i < 2 ^ b :=
  (card_lt_card (filter_ssubset.2 ⟨i, mem_univ i, by omega⟩)).trans_eq (card_word b)

theorem num_ranks (key : Word b → Word d) (i : Word b) : num (ranks key i) = rank (fun j => num (key j)) i :=
  num_bin (rank_lt _ _)

/-- The ranks follow the order of the keys, and ties are broken by place. -/
theorem rank_lt_rank : rank key i < rank key j ↔ key i < key j ∨ key i = key j ∧ num i < num j := by
  refine ⟨fun lt => by_contra fun later => lt.not_ge (card_le_card fun k => ?_),
    fun earlier => card_lt_card ⟨fun k => ?_, fun all => ?_⟩⟩
  · simp only [mem_filter, mem_univ, true_and]; omega
  · simp only [mem_filter, mem_univ, true_and]; omega
  · have := (mem_filter.1 (all (mem_filter.2 ⟨mem_univ i, earlier⟩))).2
    omega

variable {r : Word b → Word b}

theorem bijective_of_order (order : ∀ i j, key i < key j ∨ key i = key j ∧ num i < num j → num (r i) < num (r j)) :
    Bijective r :=
  Finite.injective_iff_bijective.1 fun i j same => num_injective <| by
    have := order i j
    have := order j i
    have := congrArg num same
    omega

theorem ranks_bijective (key : Word b → Word d) : Bijective (ranks key) :=
  bijective_of_order (key := fun j => num (key j)) fun i j earlier => by
    rw [num_ranks, num_ranks]
    exact rank_lt_rank.2 earlier

/-- Any numbering `r` of the places in this order consists of the ranks. -/
theorem rank_eq_of_order (order : ∀ i j, key i < key j ∨ key i = key j ∧ num i < num j → num (r i) < num (r j))
    (i : Word b) : rank key i = num (r i) := by
  have bijective := bijective_of_order order
  refine (card_bij (fun j _ => num (r j)) (fun j hj => mem_range.2 (order j i (mem_filter.1 hj).2))
    (fun _ _ _ _ same => bijective.1 (num_injective same)) fun t ht => ?_).trans (card_range _)
  replace ht := mem_range.1 ht
  obtain ⟨j, hj⟩ := bijective.2 (bin b t)
  have value : num (r j) = t := by rw [hj, num_bin (ht.trans (num_lt _))]
  have other : num j ≠ num i := fun same => by rw [num_injective same] at value; omega
  exact ⟨j, mem_filter.2 ⟨mem_univ j, by have := order i j; omega⟩, value⟩

theorem eq_ranks_of_order {key : Word b → Word d}
    (order : ∀ i j, num (key i) < num (key j) ∨ num (key i) = num (key j) ∧ num i < num j → num (r i) < num (r j)) :
    r = ranks key :=
  funext fun i => by rw [ranks, rank_eq_of_order order, bin_num]

end ArbitraryGates
