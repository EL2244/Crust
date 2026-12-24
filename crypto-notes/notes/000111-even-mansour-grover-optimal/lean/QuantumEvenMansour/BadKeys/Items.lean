import QuantumEvenMansour.Basic.Chains
import QuantumEvenMansour.BadKeys.FewChains
import QuantumEvenMansour.BadKeys.Overflow

/-! # The hash table of an interval (Definition 11.7)

The buckets are the outputs of the first round and the inputs of the last. A recorded point is a closed bucket. The items
are the chains, for all keys together, that cover the inner rounds, and an item may be stored at either of its endpoints. -/

noncomputable section
namespace QuantumEvenMansour.BadKeys
open Finset Function
variable {X Key : Type} [Fintype X] [DecidableEq X] [AddCommGroup X] [Fintype Key] {w n t : ℕ} {k : Key → ℕ → X}
  {I J : ℕ → Table X}

/-- The walk `z` follows entries of `I` through all the inner rounds. -/
def IsChain (w : ℕ) (I : ℕ → Table X) (k z : ℕ → X) : Prop := ∀ i, 0 < i → i + 1 < w → (z i + k i, z (i + 1)) ∈ I i

/-- An item is named by its key and its two endpoints. This says that `z` is the chain of the item `a`. -/
def IsChainOf (w : ℕ) (k : Key → ℕ → X) (I : ℕ → Table X) (a : Key × X × X) (z : ℕ → X) : Prop :=
  IsChain w I (k a.1) z ∧ a.2.1 = z 1 ∧ a.2.2 = z (w - 1) + k a.1 (w - 1)

open Classical in
/-- The items of the table. -/
def items (w : ℕ) (k : Key → ℕ → X) (I : ℕ → Table X) : Finset (Key × X × X) := {a | ∃ z, IsChainOf w k I a z}

/-- The two buckets of an item. -/
def endpoints (a : Key × X × X) : Finset (Bool × X) := {(true, a.2.1), (false, a.2.2)}

/-- The buckets that are recorded points. -/
def closed (w : ℕ) (I : ℕ → Table X) : Finset (Bool × X) :=
  (I 0).image (fun e => (true, e.2)) ∪ (I (w - 1)).image fun e => (false, e.1)

theorem mem_items {a : Key × X × X} : a ∈ items w k I ↔ ∃ z, IsChainOf w k I a z := by simp [items]

theorem items_mono (sub : ∀ i, 0 < i → i + 1 < w → J i ⊆ I i) : items w k J ⊆ items w k I := fun _ mem =>
  mem_items.2 ((mem_items.1 mem).imp fun _ h => ⟨fun i h0 h1 => sub i h0 h1 (h.1 i h0 h1), h.2⟩)

omit [Fintype X] [AddCommGroup X] in
theorem closed_mono (sub : ∀ i, J i ⊆ I i) : closed w J ⊆ closed w I :=
  union_subset_union (image_subset_image (sub _)) (image_subset_image (sub _))

omit [Fintype X] [AddCommGroup X] in
theorem card_closed_le (bounded : Bounded t I) : #(closed w I) ≤ 2 * t := by
  grw [closed, card_union_le, card_image_le, card_image_le, (bounded 0).2, (bounded (w - 1)).2, two_mul]

omit [Fintype X] [DecidableEq X] [Fintype Key] in
/-- A chain is determined by its key and any one of its points. -/
theorem IsChainOf.unique (matching : ∀ i, IsMatching (I i)) {a a' : Key × X × X} {z z' : ℕ → X} (h : IsChainOf w k I a z)
    (h' : IsChainOf w k I a' z') (key : a.1 = a'.1) {j : ℕ} (hj : j + 1 < w) (meet : z (j + 1) = z' (j + 1)) : a = a' := by
  have follow (i : ℕ) (hi : i + 1 < w) : z (i + 1) = z' (i + 1) ↔ z 1 = z' 1 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [← ih (by omega)]
      simpa [key] using (matching _ _ (h.1 (i + 1) i.succ_pos hi) _ (h'.1 (i + 1) i.succ_pos hi)).symm
  have first := (follow j hj).1 meet
  have last := (follow (w - 2) (by omega)).2 first
  rw [show w - 2 + 1 = w - 1 by omega] at last
  exact Prod.ext key (Prod.ext (by rw [h.2.1, h'.2.1, first]) (by rw [h.2.2, h'.2.2, last, key]))

/-- A long chain at `x` contains an item that can be stored nowhere but at `x`. -/
theorem exists_item_of_long (hw : 2 ≤ w) {K : Key} {x : Point ℕ X} (long : Long w I (k K) x) :
    ∃ a ∈ items w k I, a.1 = K ∧ endpoints a ⊆ insert x.2 (closed w I) := by
  obtain ⟨j, b, x⟩ := x
  obtain ⟨-, z, through, chain⟩ := long
  dsimp only at through chain
  refine ⟨(K, z 1, z (w - 1) + k K (w - 1)), mem_items.2 ⟨z, fun i h0 h1 => ?_, rfl, rfl⟩, rfl,
    insert_subset ?_ (singleton_subset_iff.2 ?_)⟩
  · exact (chain i (by omega)).resolve_right fun ⟨_, outer⟩ => by split_ifs at outer <;> omega
  · obtain mem | ⟨rfl, outer⟩ := chain 0 (by omega)
    · exact mem_insert_of_mem (mem_union_left _ (mem_image.2 ⟨_, mem, rfl⟩))
    cases b
    · simp at outer; omega
    · exact mem_insert.2 (.inl (congrArg _ through))
  · obtain mem | ⟨rfl, outer⟩ := chain (w - 1) (by omega)
    · exact mem_insert_of_mem (mem_union_right _ (mem_image.2 ⟨_, mem, rfl⟩))
    cases b
    · exact mem_insert.2 (.inl (congrArg _ through))
    · simp at outer; omega

/-! ## In a sparse database, few buckets are full -/

/-- The database is small, and sparse in every inner round, and each round key determines the key. -/
structure Tame (w n t : ℕ) (k : Key → ℕ → X) (I : ℕ → Table X) : Prop where
  injective : ∀ i, 0 < i → i < w → Injective (k · i)
  bounded : Bounded t I
  sparse : ∀ i, 0 < i → i + 1 < w → Sparse n (k · i) (k · (i + 1)) (I i)
  one_le : 1 ≤ n
  small : 2 * t ≤ 2 ^ n

/-- Few items enter round `i` from a point of `A` and leave round `i + 1` for another. -/
theorem Tame.card_le (tame : Tame w n t k I) {i : ℕ} (h0 : 0 < i) (h1 : i + 2 < w) (A : Finset X)
    {G : Finset (Key × X × X)} (through : ∀ a ∈ G, ∃ z, IsChainOf w k I a z ∧ z i ∈ A ∧ z (i + 2) + k a.1 (i + 2) ∈ A) :
    #G ≤ 64 * n ^ 3 * (#A + t) := by
  have middle := tame.injective (i + 1) (by omega) (by omega)
  refine le_trans ?_ (card_linked_le (tame.injective i h0 (by omega)) middle (tame.injective (i + 2) (by omega) h1)
    tame.one_le (tame.bounded i).1 (tame.bounded (i + 1)).1 (tame.sparse i h0 (by omega)) (tame.sparse (i + 1) (by omega) h1)
    (two_mul t ▸ Nat.add_le_add (tame.bounded _).2 (tame.bounded _).2) tame.small A)
  refine card_le_card_of_forall_subsingleton
    (fun a p => ∃ z, IsChainOf w k I a z ∧ p.1.2 = z (i + 1) ∧ p.2.1 = p.1.2 + k a.1 (i + 1)) (fun a ha => ?_) ?_
  · obtain ⟨z, chain, left, right⟩ := through a ha
    exact ⟨((z i + k a.1 i, z (i + 1)), (z (i + 1) + k a.1 (i + 1), z (i + 2))),
      mem_filter.2 ⟨mem_product.2 ⟨chain.1 i h0 (by omega), chain.1 (i + 1) (by omega) h1⟩,
        a.1, by simpa using left, rfl, right⟩, z, chain, rfl, rfl⟩
  · rintro p - a ⟨-, z, chain, point, link⟩ a' ⟨-, z', chain', point', link'⟩
    exact chain.unique (fun i => (tame.bounded i).1) chain' (middle (add_left_cancel (link.symm.trans link')))
      (j := i) (by omega) (point.symm.trans point')

theorem Tame.room_four (tame : Tame 4 n t k I) :
    ∃ full, #full ≤ 5 * t ∧ HasRoom endpoints (2 * (64 * n ^ 3) + 1) (items 4 k I) (closed 4 I) full := by
  classical
  have one_le := tame.one_le
  have thin (S : Finset (Bool × X)) : #{a ∈ items 4 k I | endpoints a ⊆ S} ≤ 64 * n ^ 3 * (#S + t) := by
    refine (tame.card_le (i := 1) one_pos (by norm_num) (S.image Prod.snd) fun a ha => ?_).trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right card_image_le t))
    obtain ⟨z, chain⟩ := mem_items.1 (mem_filter.1 ha).1
    exact ⟨z, chain, mem_image.2 ⟨(true, a.2.1), (mem_filter.1 ha).2 (by simp [endpoints]), chain.2.1⟩,
      mem_image.2 ⟨(false, a.2.2), (mem_filter.1 ha).2 (by simp [endpoints]), chain.2.2⟩⟩
  obtain ⟨full, size, room⟩ := exists_room_of_thin endpoints (by positivity) thin (closed 4 I)
  exact ⟨full, by linarith [card_closed_le (w := 4) tame.bounded], room⟩

theorem Tame.room_six (tame : Tame 6 n t k I) :
    ∃ full, #full ≤ (384 * n ^ 3 + 2) * t ∧ HasRoom endpoints 1 (items 6 k I) (closed 6 I) full := by
  classical
  refine ⟨_, ?_, hasRoom_one endpoints _ _⟩
  have recorded : #((I 1).image Prod.snd ∪ (I 4).image Prod.fst) ≤ t + t := by
    grw [card_union_le, card_image_le, card_image_le, (tame.bounded 1).2, (tame.bounded 4).2]
  have few : #(items 6 k I) ≤ 64 * n ^ 3 * (t + t + t) := by
    refine (tame.card_le (i := 2) two_pos (by norm_num) _ fun a ha => ?_).trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right recorded t))
    obtain ⟨z, chain⟩ := mem_items.1 ha
    exact ⟨z, chain, mem_union_left _ (mem_image.2 ⟨_, chain.1 1 one_pos (by norm_num), rfl⟩),
      mem_union_right _ (mem_image.2 ⟨_, chain.1 4 (by norm_num) (by norm_num), rfl⟩)⟩
  linarith [card_union_le ((items 6 k I).biUnion endpoints) (closed 6 I), card_closed_le (w := 6) tame.bounded,
    card_biUnion_le_card_mul (items 6 k I) endpoints 2 fun _ _ => card_le_two]

end QuantumEvenMansour.BadKeys
