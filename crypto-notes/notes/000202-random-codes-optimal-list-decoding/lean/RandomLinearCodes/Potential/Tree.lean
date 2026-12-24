import RandomLinearCodes.Potential.FlagPartition

/-!
# The tree of a list (Definition 3.3 and equation (3.1))

Split a list along a flag, split each part in the same way, and continue down to single messages. Every coincidence of
the list is counted in exactly one of these splits. In particular, the dimensions of the splits of a list of `L + 1`
messages add up to `L`, whether its span is large or small.
-/

noncomputable section

open Finset

namespace RandomLinearCodes

variable {F : Type} [Field F] {k : ℕ} {S : Finset (Fin k → F)}

instance : DecidableEq (FlagPartition F k) := Classical.decEq _

/-- One flag partition of every set with at least two points. The results on trees hold for every such choice. -/
class Splitting (F : Type) [Field F] (k : ℕ) where
  /-- The partition that is fixed for `S`. -/
  split : ∀ S : Finset (Fin k → F), 2 ≤ #S → FlagPartition F k
  points_split : ∀ S h, (split S h).points = S

/-- There is such a choice. -/
instance Splitting.nonempty : Nonempty (Splitting F k) :=
  ⟨⟨fun _ h => (exists_flagPartition h).choose, fun _ h => (exists_flagPartition h).choose_spec⟩⟩

section Tree

variable [Splitting F k]

/-- **Definition 3.3.** The flag partitions that we pass through as we split `S` down to single messages. -/
def tree (S : Finset (Fin k → F)) : Finset (FlagPartition F k) :=
  if h : 2 ≤ #S then
    let P := Splitting.split S h
    insert P (univ.biUnion fun j => tree (P.part j))
  else ∅
termination_by #S
decreasing_by exact (P.card_part_lt j).trans_eq (congrArg card (Splitting.points_split S h))

/-- The tree whose first split is `P`. -/
def FlagPartition.subtree (P : FlagPartition F k) : Finset (FlagPartition F k) :=
  insert P (univ.biUnion fun j => tree (P.part j))

/-- Induction along the tree, for a claim about a set and its tree. -/
@[elab_as_elim]
theorem tree_induction {motive : Finset (Fin k → F) → Finset (FlagPartition F k) → Prop} (S : Finset (Fin k → F))
    (leaf : ∀ S, #S ≤ 1 → motive S ∅)
    (split : ∀ P : FlagPartition F k, (∀ j, motive (P.part j) (tree (P.part j))) → motive P.points P.subtree) :
    motive S (tree S) := by
  fun_induction tree S with
  | case1 S h P ih => exact (congrArg (motive · P.subtree) (Splitting.points_split S h)).mp (split P ih)
  | case2 S h => exact leaf S (by omega)

theorem points_subset_of_mem_tree {Q : FlagPartition F k} : Q ∈ tree S → Q.points ⊆ S := by
  refine tree_induction S (by simp) fun P ih hQ => ?_
  obtain rfl | hQ := mem_insert.1 hQ
  · exact Subset.refl _
  · obtain ⟨j, -, hQ⟩ := mem_biUnion.1 hQ
    exact (ih j hQ).trans (P.part_subset j)

namespace FlagPartition

variable (P : FlagPartition F k)

/-! The union in the definition of the tree is disjoint. -/

theorem notMem_trees : P ∉ univ.biUnion fun j => tree (P.part j) := fun h => by
  obtain ⟨j, -, h⟩ := mem_biUnion.1 h
  exact (P.card_part_lt j).not_ge (card_le_card (points_subset_of_mem_tree h))

theorem disjoint_trees : Set.PairwiseDisjoint (↑(univ : Finset (Fin (P.dim + 1)))) fun j => tree (P.part j) :=
  fun _ _ _ _ hij => disjoint_left.2 fun Q hi hj =>
    hij (P.eq_of_mem_part (points_subset_of_mem_tree hi (Q.frame_mem 0)) (points_subset_of_mem_tree hj (Q.frame_mem 0)))

theorem sum_subtree (f : FlagPartition F k → ℕ) : ∑ Q ∈ P.subtree, f Q = f P + ∑ j, ∑ Q ∈ tree (P.part j), f Q := by
  rw [subtree, sum_insert P.notMem_trees, sum_biUnion P.disjoint_trees]

theorem prod_subtree (f : FlagPartition F k → ℝ) : ∏ Q ∈ P.subtree, f Q = f P * ∏ j, ∏ Q ∈ tree (P.part j), f Q := by
  rw [subtree, prod_insert P.notMem_trees, prod_biUnion P.disjoint_trees]

end FlagPartition

end Tree

/-! ## Coincidences

Fix one position. Let `A x` say that the message `x` agrees with the received word there. Subtraction in `ℕ` stops at 0. -/

variable (A : (Fin k → F) → Prop) [DecidablePred A]

/-- The number of messages of `S` that agree. -/
def agreeing (S : Finset (Fin k → F)) : ℕ := #{x ∈ S | A x}

/-- Every agreeing message after the first is a *coincidence* of the list. -/
def coincidences (S : Finset (Fin k → F)) : ℕ := agreeing A S - 1

theorem agreeing_le (S : Finset (Fin k → F)) : agreeing A S ≤ #S := card_filter_le _ _

namespace FlagPartition

variable (P : FlagPartition F k)

/-- A part agrees whenever one of its members does. -/
def agreeingParts : Finset (Fin (P.dim + 1)) := {j | 0 < agreeing A (P.part j)}

/-- Every agreeing part after the first is a coincidence between parts. -/
def coincidencesBetween : ℕ := #(P.agreeingParts A) - 1

theorem mem_agreeingParts {j : Fin (P.dim + 1)} : j ∈ P.agreeingParts A ↔ 0 < agreeing A (P.part j) := by
  simp [agreeingParts]

theorem sum_agreeing_part : ∑ j, agreeing A (P.part j) = agreeing A P.points := by
  simp only [agreeing, card_filter, sum_part]

/-- A coincidence is either between parts or inside a part. -/
theorem between_add_inside : P.coincidencesBetween A + ∑ j, coincidences A (P.part j) = coincidences A P.points := by
  have count : #(P.agreeingParts A) + ∑ j, coincidences A (P.part j) = agreeing A P.points := by
    rw [← sum_agreeing_part, agreeingParts, card_filter, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by unfold coincidences; split_ifs <;> omega
  have none (h : #(P.agreeingParts A) = 0) : ∑ j, coincidences A (P.part j) = 0 := sum_eq_zero fun j _ => by
    have := (P.mem_agreeingParts A (j := j)).not.1 (by simp [card_eq_zero.1 h])
    unfold coincidences
    omega
  rw [coincidencesBetween, coincidences]
  omega

end FlagPartition

variable [Splitting F k]

/-- Every coincidence of the list is counted in exactly one split. -/
theorem sum_coincidencesBetween (S : Finset (Fin k → F)) : ∑ P ∈ tree S, P.coincidencesBetween A = coincidences A S := by
  refine tree_induction S (fun S hS => ?_) fun P ih => ?_
  · exact (Nat.sub_eq_zero_of_le ((agreeing_le A S).trans hS)).symm
  · simp only [P.sum_subtree, ih, P.between_add_inside A]

/-- **Equation (3.1),** which is the case in which every message agrees. -/
theorem sum_dim (S : Finset (Fin k → F)) : ∑ P ∈ tree S, P.dim = #S - 1 := by
  simpa [FlagPartition.coincidencesBetween, FlagPartition.agreeingParts, coincidences, agreeing, FlagPartition.part_nonempty]
    using sum_coincidencesBetween (fun _ => True) S

end RandomLinearCodes
