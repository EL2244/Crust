import Mathlib

/-! # The overflow of a cuckoo hash table

Each item `a` may be stored in any of the buckets `ends a`. The buckets in `closed` hold nothing, and each other bucket
holds `L` items. By Hall's theorem, the number of items that do not fit is the largest surplus of a set of buckets: the
number of items confined to the set, less its capacity. The paper calls this number the nullity. We take the formula as the
definition, and the supermodularity of the surplus then does all the work of the paper's matroid. -/

noncomputable section
namespace QuantumEvenMansour.BadKeys
open Finset
variable {α β : Type} [DecidableEq β] (ends : α → Finset β) (L : ℕ)

/-- The items of `G` that can be stored only in `S`, less the capacity of `S`. -/
def surplus (G : Finset α) (closed S : Finset β) : ℤ := (#{a ∈ G | ends a ⊆ S} : ℤ) - L * #(S \ closed)

/-- The number of items of `G` that do not fit. -/
def overflow [Fintype β] (G : Finset α) (closed : Finset β) : ℤ := univ.sup' univ_nonempty (surplus ends L G closed)

theorem surplus_supermodular [DecidableEq α] (G G' : Finset α) (Z Z' S S' : Finset β) :
    surplus ends L G Z S + surplus ends L G' Z' S' ≤
      surplus ends L (G ∪ G') (Z ∪ Z') (S ∪ S') + surplus ends L (G ∩ G') (Z ∩ Z') (S ∩ S') := by
  have items : #{a ∈ G | ends a ⊆ S} + #{a ∈ G' | ends a ⊆ S'} ≤
      #{a ∈ G ∪ G' | ends a ⊆ S ∪ S'} + #{a ∈ G ∩ G' | ends a ⊆ S ∩ S'} := by
    rw [← card_union_add_card_inter]
    refine Nat.add_le_add (card_le_card fun a => ?_) (card_le_card fun a => ?_)
    · simp only [mem_union, mem_filter]
      exact fun h => h.elim (fun h => ⟨.inl h.1, h.2.trans subset_union_left⟩)
        fun h => ⟨.inr h.1, h.2.trans subset_union_right⟩
    · simp only [mem_inter, mem_filter]
      exact fun h => ⟨⟨h.1.1, h.2.1⟩, subset_inter h.1.2 h.2.2⟩
  have buckets : #((S ∪ S') \ (Z ∪ Z')) + #((S ∩ S') \ (Z ∩ Z')) ≤ #(S \ Z) + #(S' \ Z') := by
    rw [← card_union_add_card_inter, ← card_union_add_card_inter (S \ Z)]
    refine Nat.add_le_add (card_le_card fun a => ?_) (card_le_card fun a => ?_) <;>
      simp only [mem_union, mem_inter, mem_sdiff] <;> grind
  have capacity := Nat.mul_le_mul_left L buckets
  simp only [surplus]
  zify at items capacity
  linarith

variable [Fintype β]

theorem surplus_le (G : Finset α) (Z S : Finset β) : surplus ends L G Z S ≤ overflow ends L G Z :=
  le_sup' _ (mem_univ S)

theorem exists_surplus (G : Finset α) (Z : Finset β) : ∃ S, overflow ends L G Z = surplus ends L G Z S :=
  (exists_mem_eq_sup' univ_nonempty _).imp fun _ h => h.2

theorem overflow_nonneg (G : Finset α) (Z : Finset β) : 0 ≤ overflow ends L G Z :=
  le_trans (by simp [surplus]) (surplus_le ends L G Z ∅)

theorem overflow_empty (Z : Finset β) : overflow ends L ∅ Z = 0 := by
  refine le_antisymm (sup'_le _ _ fun S _ => ?_) (overflow_nonneg ..)
  simp only [surplus, filter_empty, card_empty, Nat.cast_zero, zero_sub, neg_nonpos]
  positivity

theorem overflow_mono {G G' : Finset α} (sub : G ⊆ G') (Z : Finset β) : overflow ends L G Z ≤ overflow ends L G' Z :=
  sup'_le _ _ fun S _ =>
    le_trans (sub_le_sub_right (Nat.cast_le.2 (card_le_card (filter_subset_filter _ sub))) _) (surplus_le ends L G' Z S)

/-- Closing a bucket displaces at most `L` items. -/
theorem overflow_close_le (G : Finset α) {Z Z' : Finset β} (b : β) (sub : Z' ⊆ insert b Z) :
    overflow ends L G Z' ≤ overflow ends L G Z + L := by
  refine sup'_le _ _ fun S _ => ?_
  have buckets : #(S \ Z) ≤ #(S \ Z') + 1 := by
    refine (card_le_card fun a => ?_).trans (card_insert_le b _)
    have := @sub a
    simp only [mem_insert, mem_sdiff] at *
    grind
  have capacity := Nat.mul_le_mul_left L buckets
  have before := surplus_le ends L G Z S
  simp only [surplus] at *
  zify at capacity
  linarith

/-- Every bucket outside `full` could take one more item. -/
def HasRoom (G : Finset α) (closed full : Finset β) : Prop :=
  ∀ S, surplus ends L G closed S + #(S \ full) ≤ overflow ends L G closed

variable [DecidableEq α]

omit [Fintype β] in
theorem surplus_le_add (G G' : Finset α) (Z S : Finset β) :
    surplus ends L G' Z S ≤ surplus ends L G Z S + #{a ∈ G' \ G | ends a ⊆ S} := by
  have : #{a ∈ G' | ends a ⊆ S} ≤ #{a ∈ G | ends a ⊆ S} + #{a ∈ G' \ G | ends a ⊆ S} := by
    refine (card_le_card fun a => ?_).trans (card_union_le _ _)
    by_cases h : a ∈ G <;> simp [h]
  simp only [surplus]
  omega

/-- Each new item raises the overflow by at most one. -/
theorem overflow_le_add (G G' : Finset α) (Z : Finset β) : overflow ends L G' Z ≤ overflow ends L G Z + #(G' \ G) :=
  sup'_le _ _ fun S _ => (surplus_le_add ends L G G' Z S).trans
    (add_le_add (surplus_le ..) (Nat.cast_le.2 (card_filter_le _ _)))

/-- If the new items have distinct homes, then only those whose home is full can raise the overflow. -/
theorem HasRoom.overflow_le {ends : α → Finset β} {L : ℕ} {G G' : Finset α} {Z full : Finset β}
    (room : HasRoom ends L G Z full) (home : α → β) (mem : ∀ a, home a ∈ ends a)
    (distinct : ∀ a ∈ G' \ G, ∀ a' ∈ G' \ G, home a = home a' → a = a') :
    overflow ends L G' Z ≤ overflow ends L G Z + #{a ∈ G' \ G | home a ∈ full} := by
  refine sup'_le _ _ fun S _ => ?_
  have housed : #({a ∈ G' \ G | ends a ⊆ S} \ {a ∈ G' \ G | home a ∈ full}) ≤ #(S \ full) := by
    refine card_le_card_of_injOn home (fun a ha => ?_) fun a ha a' ha' =>
      distinct a (mem_filter.1 (mem_sdiff.1 ha).1).1 a' (mem_filter.1 (mem_sdiff.1 ha').1).1
    obtain ⟨new, inside⟩ := mem_filter.1 (mem_sdiff.1 ha).1
    exact mem_sdiff.2 ⟨inside (mem a), fun h => (mem_sdiff.1 ha).2 (mem_filter.2 ⟨new, h⟩)⟩
  have split := card_le_card_sdiff_add_card (s := {a ∈ G' \ G | ends a ⊆ S}) (t := {a ∈ G' \ G | home a ∈ full})
  have := surplus_le_add ends L G G' Z S
  have := room S
  omega

/-- A set of buckets that is most crowded at the capacity `L` contains all the open buckets that must be full at the
capacity `L + 1`. It plays the part of the paper's core. -/
theorem hasRoom_of_crowded {G : Finset α} {Z crowded : Finset β}
    (most : ∀ S, surplus ends L G Z (S ∪ crowded) ≤ surplus ends L G Z crowded) :
    HasRoom ends (L + 1) G Z (crowded ∪ Z) := by
  intro S
  have super := surplus_supermodular ends L G G Z Z S crowded
  simp only [union_self, inter_self] at super
  have split : #(S \ (crowded ∪ Z)) + #((S ∩ crowded) \ Z) = #(S \ Z) := by
    rw [← card_sdiff_add_card_inter (S \ Z) crowded]
    congr 2 <;> ext b <;> simp only [mem_union, mem_inter, mem_sdiff] <;> grind
  have inside := surplus_le ends (L + 1) G Z (S ∩ crowded)
  have outside := most S
  simp only [surplus] at super inside outside ⊢
  zify at split
  push_cast at inside ⊢
  linarith

/-- If no set of buckets confines many more items than it has buckets, then few buckets are full. -/
theorem exists_room_of_thin {G : Finset α} {D t : ℕ} (pos : 0 < D) (thin : ∀ S, #{a ∈ G | ends a ⊆ S} ≤ D * (#S + t))
    (Z : Finset β) : ∃ full, #full ≤ 2 * #Z + t ∧ HasRoom ends (2 * D + 1) G Z full := by
  obtain ⟨S, most⟩ := exists_surplus ends (2 * D) G Z
  refine ⟨S ∪ Z, ?_, hasRoom_of_crowded ends _ fun _ => most ▸ surplus_le ..⟩
  have crowded : 2 * D * #(S \ Z) ≤ #{a ∈ G | ends a ⊆ S} := by
    have := overflow_nonneg ends (2 * D) G Z
    rw [most, surplus, sub_nonneg] at this
    exact_mod_cast this
  have few : 2 * #(S \ Z) ≤ #S + t := Nat.le_of_mul_le_mul_left (by linarith [thin S]) pos
  have := card_le_card_sdiff_add_card (s := S) (t := Z)
  have := card_union_le (S \ Z) Z
  rw [sdiff_union_self_eq_union] at this
  omega

/-- A bucket of size one has room if it is open and no item may use it. -/
theorem hasRoom_one (G : Finset α) (Z : Finset β) : HasRoom ends 1 G Z (G.biUnion ends ∪ Z) := by
  refine hasRoom_of_crowded ends 0 fun S => ?_
  simp only [surplus, Nat.cast_zero, zero_mul, sub_zero, Nat.cast_le]
  exact card_le_card fun a ha => mem_filter.2 ⟨(mem_filter.1 ha).1, subset_biUnion_of_mem ends (mem_filter.1 ha).1⟩

end QuantumEvenMansour.BadKeys
