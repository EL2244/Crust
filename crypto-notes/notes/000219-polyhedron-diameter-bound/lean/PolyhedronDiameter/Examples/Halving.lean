import PolyhedronDiameter.Minors

/-!
# One halving costs a factor of order d (Section 2.3)

The argument of Kalai and Kleitman, and the example which shows that, for convex sequences, its cost cannot be lowered
below order d. The main proof uses neither. The first is the pattern that Lemma 8.2 refines. The second tests the
definitions: there are long convex sequences, and their minors do not lose elements cheaply.
-/

namespace PolyhedronDiameter.Examples
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {𝒦 ℳ : List (Family V)} {d w : ℕ}

/-- **The argument of Kalai and Kleitman.** At a cost of `2 * d + 2`, half of the elements can be removed. -/
theorem halving (convex : IsConvex 𝒦) (rank : RankAtMost (unionOf 𝒦) d) (hw : 1 ≤ w) (long : (2 * d + 2) * w ≤ 𝒦.length) :
    ∃ ℳ, IsMinor ℳ 𝒦 ∧ ℳ.length = w ∧ 2 * #(support (unionOf ℳ)) ≤ Fintype.card V := by
  induction d using Nat.strong_induction_on generalizing 𝒦 with | _ d ih => ?_
  rw [add_mul] at long
  have leftLength : (𝒦.take w).length = w := by rw [List.length_take]; omega
  have rightLength : (𝒦.drop (𝒦.length - w)).length = w := by rw [List.length_drop]; omega
  by_cases disjoint : Disjoint (support (unionOf (𝒦.take w))) (support (unionOf (𝒦.drop (𝒦.length - w))))
  · -- The windows have no element in common. Keep the one with fewer.
    have total := (card_union_of_disjoint disjoint).symm.trans_le (card_le_univ _)
    obtain fewer | fewer := le_total #(support (unionOf (𝒦.take w))) #(support (unionOf (𝒦.drop (𝒦.length - w))))
    · exact ⟨_, .of_infix (𝒦.take_prefix w).isInfix (List.ne_nil_of_length_pos (by omega)) convex, leftLength, by omega⟩
    · exact ⟨_, .of_infix (𝒦.drop_suffix _).isInfix (List.ne_nil_of_length_pos (by omega)) convex, rightLength, by omega⟩
  -- Otherwise take the link of a common element, which lowers the rank.
  obtain ⟨x, first, last⟩ := not_disjoint_iff.1 disjoint
  rw [mem_support] at first last
  obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := by
    obtain ⟨K, hK, face⟩ := mem_unionOf.1 first
    exact Nat.exists_eq_add_one.2 (rank {x} (subset_unionOf (List.mem_of_mem_take hK) face))
  have room : (2 * d + 2) * w + 2 * w ≤ 𝒦.length := long
  have pos : 0 < (2 * d + 2) * w := Nat.mul_pos (by omega) hw
  obtain ⟨ℳ, minor, shorter, inside⟩ := convex.between_windows (by omega) first last
  have lower : RankAtMost (unionOf ℳ) d := fun U hU => by
    obtain ⟨disjoint, face⟩ := mem_link.1 (inside hU)
    exact Nat.le_of_succ_le_succ ((card_union_of_disjoint disjoint).symm.trans_le (rank _ face))
  obtain ⟨𝒩, inner, rest⟩ := ih d d.lt_succ_self (minor.isConvex convex) lower (by omega)
  exact ⟨𝒩, inner.trans minor, rest⟩

/-- The sets with at most `i` elements in `A` and at most `d - i` outside it. -/
def block (A : Finset V) (d i : ℕ) : Finset (Finset V) := {T | #(T ∩ A) ≤ i ∧ #(T \ A) + i ≤ d}

theorem mem_block {A T : Finset V} {i : ℕ} : T ∈ block A d i ↔ #(T ∩ A) ≤ i ∧ #(T \ A) + i ≤ d := by simp [block]

/-- The sequence that repeats each of the `d + 1` blocks `w` times. -/
def blocks (A : Finset V) (d w : ℕ) : List (Family V) := (List.range ((d + 1) * w)).map fun s => block A d (s / w)

theorem blocks_convex (A : Finset V) : IsConvex (blocks A d w) where
  isComplex _ term := by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 term
    have : s / w < d + 1 := Nat.div_lt_of_lt_mul (mul_comm _ w ▸ List.mem_range.1 hs)
    refine ⟨mem_block.2 (by simp; omega), fun T S le hT => ?_⟩
    have inside : #(S ∩ A) ≤ #(T ∩ A) := card_le_card (inter_subset_inter le Subset.rfl)
    have outside : #(S \ A) ≤ #(T \ A) := card_le_card (sdiff_subset_sdiff le Subset.rfl)
    rw [mem_coe, mem_block] at hT ⊢
    omega
  between _ _ _ three T hT := by
    obtain ⟨i, j, k, order, rfl, rfl, rfl⟩ := three_of_map three
    have increasing : (i < j ∧ i < k) ∧ j < k := by simpa using List.pairwise_lt_range.sublist order
    have : i / w ≤ j / w := Nat.div_le_div_right increasing.1.1.le
    have : j / w ≤ k / w := Nat.div_le_div_right increasing.2.le
    simp only [mem_inter, mem_block] at hT ⊢
    omega

theorem blocks_rank (A : Finset V) : RankAtMost (unionOf (blocks A d w)) d := fun T hT => by
  obtain ⟨_, term, face⟩ := mem_unionOf.1 hT
  obtain ⟨s, -, rfl⟩ := List.mem_map.1 term
  have := card_inter_add_card_sdiff T A
  rw [mem_block] at face
  omega

/-- **Example 2.4.** A minor that is longer than one block keeps more than half of the elements. -/
theorem blocks_support {A : Finset V} (large : 2 * d ≤ Fintype.card V) (minor : IsMinor ℳ (blocks A d w))
    (long : w < ℳ.length) : Fintype.card V < 2 * #(support (unionOf ℳ)) := by
  obtain ⟨_, S, isRun, -, face, rfl⟩ := minor
  obtain ⟨run, places, rfl⟩ := List.infix_map_iff.1 isRun
  simp only [List.length_map] at long
  -- The run meets two different blocks.
  obtain ⟨s, hs, t, ht, lt⟩ : ∃ s ∈ run, ∃ t ∈ run, s / w < t / w := by
    have hw : 0 < w :=
      Nat.pos_of_mul_pos_left (a := d + 1) (by have := places.length_le; rw [List.length_range] at this; omega)
    obtain ⟨s, hs, t, ht, ne, same⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
      (s := run.toFinset) (t := range w) (f := (· % w))
      (by rwa [card_range, List.toFinset_card_of_nodup (List.nodup_range.sublist places.sublist)])
      fun s _ => mem_range.2 (Nat.mod_lt s hw)
    rw [List.mem_toFinset] at hs ht
    obtain lt | eq | lt := lt_trichotomy (s / w) (t / w)
    exacts [⟨s, hs, t, ht, lt⟩, (ne (Nat.ext_div_mod eq same)).elim, ⟨t, ht, s, hs, lt⟩]
  have early := mem_block.1 (face _ (List.mem_map_of_mem hs))
  have late := mem_block.1 (face _ (List.mem_map_of_mem ht))
  -- So `S` has fewer than `d` elements, and any other element can be added to it in one of the two.
  have size := card_inter_add_card_sdiff S A
  refine lt_of_lt_of_le (by rw [card_compl]; omega) (Nat.mul_le_mul_left 2 (card_le_card (s := Sᶜ) fun x hx => ?_))
  have added {s} (hs : s ∈ run) (h : insert x S ∈ block A d (s / w)) :
      x ∈ support (unionOf ((run.map fun s => block A d (s / w)).map (link · S))) :=
    mem_support.2 <| subset_unionOf (List.mem_map_of_mem (List.mem_map_of_mem hs)) <|
      mem_link.2 ⟨disjoint_singleton_left.2 (mem_compl.1 hx), insert_eq x S ▸ h⟩
  by_cases inA : x ∈ A
  · have := card_insert_le x (S ∩ A)
    exact added ht (by rw [mem_block, insert_inter_of_mem inA, insert_sdiff_of_mem _ inA]; omega)
  · have := card_insert_le x (S \ A)
    exact added hs (by rw [mem_block, insert_inter_of_notMem inA, insert_sdiff_of_notMem _ inA]; omega)

end PolyhedronDiameter.Examples
