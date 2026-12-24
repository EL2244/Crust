import MerkleOptimal.Oracles.Permutations

/-!
# Finishing a table that is half read

Eve's own queries make a table smaller, and so make its remaining entries more correlated. Her one precaution is to read
the rest of a table as soon as she has read half of it. This is the map `cl` of Section 8. It at most doubles the
entries that she reads. In Section 12 she also reads the tables of some `small` keys before she starts.

The queries to the key `κ` form a type `Query κ`, in which `forward κ x` is the query that encrypts `x`.
-/

noncomputable section
namespace MerkleOptimal
open Finset
open scoped Classical

variable {X Y Key : Type} {Block Query : Key → Type} (forward : ∀ κ, Block κ → Query κ)

/-- An entry answers only queries to its own key, and the entry `π κ x = y` answers the query that encrypts `x`. -/
structure RespectsKeys (answers : Entry X Y Block → Finset (X ⊕ Σ κ, Query κ)) : Prop where
  keyOf_eq : ∀ f, ∀ q ∈ answers f, keyOf f = keyOf q
  forward_mem : ∀ κ f, .inr ⟨κ, forward κ f.1⟩ ∈ answers (.inr ⟨κ, f⟩)

variable [Fintype Key] [∀ κ, Fintype (Block κ)] [∀ κ, Fintype (Query κ)] (small : Finset Key)

variable (Block) in
/-- The keys whose tables Eve reads whole, if she wants the queries `Z`. -/
def finished (Z : Finset (X ⊕ Σ κ, Query κ)) : Finset Key :=
  {κ | κ ∈ small ∨ Fintype.card (Block κ) ≤ 2 * #(keyPart κ Z)}

/-- `cl Z`. -/
def finish (Z : Finset (X ⊕ Σ κ, Query κ)) : Finset (X ⊕ Σ κ, Query κ) :=
  Z ∪ (finished Block small Z).biUnion fun κ => univ.image fun x => .inr ⟨κ, forward κ x⟩

variable {forward small} {Z : Finset (X ⊕ Σ κ, Query κ)} {κ : Key}

theorem mem_finished : κ ∈ finished Block small Z ↔ κ ∈ small ∨ Fintype.card (Block κ) ≤ 2 * #(keyPart κ Z) := by
  simp [finished]

theorem mem_finish {q : X ⊕ Σ κ, Query κ} :
    q ∈ finish forward small Z ↔ q ∈ Z ∨ ∃ κ ∈ finished Block small Z, ∃ x, .inr ⟨κ, forward κ x⟩ = q := by
  simp [finish]

theorem subset_finish (Z : Finset (X ⊕ Σ κ, Query κ)) : Z ⊆ finish forward small Z := subset_union_left

theorem finish_mono : Monotone (finish (X := X) forward small) := fun Z Z' sub =>
  union_subset_union sub <| biUnion_subset_biUnion_of_subset_left _ fun _ mem => mem_finished.2 <|
    (mem_finished.1 mem).imp_right fun half => half.trans <|
      Nat.mul_le_mul_left 2 (card_le_card fun _ mem => mem_keyPart.2 (sub (mem_keyPart.1 mem)))

/-- Finishing at most triples a set of queries. -/
theorem card_finish_le (Z : Finset (X ⊕ Σ κ, Query κ)) : #(finish forward ∅ Z) ≤ 3 * #Z :=
  calc _ ≤ #Z + ∑ κ ∈ finished Block ∅ Z, 2 * #(keyPart κ Z) :=
        (card_union_le _ _).trans <| Nat.add_le_add_left (card_biUnion_le.trans <| sum_le_sum fun κ mem =>
          card_image_le.trans ((mem_finished.1 mem).resolve_left (notMem_empty κ))) _
    _ ≤ #Z + 2 * ∑ κ, #(keyPart κ Z) :=
        Nat.add_le_add_left ((sum_le_sum_of_subset (subset_univ _)).trans (mul_sum _ _ _).ge) _
    _ ≤ _ := by have := card_eq_sum_keyPart Z; omega

namespace RespectsKeys
variable {answers : Entry X Y Block → Finset (X ⊕ Σ κ, Query κ)} (respects : RespectsKeys forward answers)
  (h : Table answers)
include respects

/-- Of a table that she does not finish, Eve reads only what she wanted. -/
theorem card_filter_le {key : Option Key} (unfinished : ∀ κ ∈ finished Block small Z, some κ ≠ key) :
    #{f ∈ (finish forward small Z).image h.entry | keyOf f = key} ≤ #{q ∈ Z | keyOf q = key} := by
  rw [filter_image]
  refine card_image_le.trans (card_le_card fun q mem => ?_)
  rw [mem_filter, respects.keyOf_eq _ q (h.mem_answers q), mem_finish] at mem
  obtain ⟨wanted | ⟨κ, done, x, rfl⟩, same⟩ := mem
  exacts [mem_filter.2 ⟨wanted, same⟩, absurd same (unfinished κ done)]

theorem card_keyPart_le (unfinished : κ ∉ finished Block small Z) :
    #(keyPart κ ((finish forward small Z).image h.entry)) ≤ #(keyPart κ Z) := by
  rw [card_keyPart, card_keyPart]
  exact respects.card_filter_le h fun _ done same => unfinished (Option.some.inj same ▸ done)

variable [Fintype X]

/-- A table has one entry for each plaintext. -/
theorem injOn_fst {F : Finset (Entry X Y Block)} (sub : F ⊆ h.entries) :
    Set.InjOn Prod.fst (keyPart κ F : Set (Block κ × Block κ)) := fun f hf g hg same => by
  have entry f (mem : f ∈ keyPart κ F) := (h.mem_answers_iff (sub (mem_keyPart.1 mem))).1 (respects.forward_mem κ f)
  have both := entry g hg
  rw [← same, entry f hf] at both
  simpa using both

/-- If Eve lacks an entry of some key, then the key is not small and she knows less than half of its table. -/
theorem less_than_half {F : Finset (Entry X Y Block)} (new : F ⊆ h.entries \ (finish forward small Z).image h.entry)
    (nonempty : (keyPart κ F).Nonempty) :
    κ ∉ small ∧ 2 * #(keyPart κ ((finish forward small Z).image h.entry)) < Fintype.card (Block κ) := by
  obtain ⟨f, mem⟩ := nonempty
  obtain ⟨entry, lacks⟩ := mem_sdiff.1 (new (mem_keyPart.1 mem))
  have unfinished : κ ∉ finished Block small Z := fun done => lacks <|
    mem_image.2 ⟨_, mem_finish.2 (.inr ⟨κ, done, f.1, rfl⟩), (h.mem_answers_iff entry).1 (respects.forward_mem κ f)⟩
  have few := respects.card_keyPart_le h unfinished
  rw [mem_finished, not_or] at unfinished
  exact ⟨unfinished.1, by omega⟩

/-- Finishing at most doubles the entries that Eve reads, apart from the small tables. -/
theorem card_image_finish_le (Z : Finset (X ⊕ Σ κ, Query κ)) :
    #((finish forward small Z).image h.entry) ≤ ∑ κ ∈ small, Fintype.card (Block κ) + 2 * #Z := by
  have hash := respects.card_filter_le h (small := small) (Z := Z) (key := none) (by simp)
  have key κ : #(keyPart κ ((finish forward small Z).image h.entry)) ≤
      (if κ ∈ small then Fintype.card (Block κ) else 0) + 2 * #(keyPart κ Z) := by
    have whole : #(keyPart κ ((finish forward small Z).image h.entry)) ≤ Fintype.card (Block κ) :=
      card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _) (respects.injOn_fst h (h.image_subset _))
    by_cases done : κ ∈ finished Block small Z
    · obtain mem | half := mem_finished.1 done
      exacts [by rw [ite_eq_left mem]; omega, by omega]
    · have := respects.card_keyPart_le h done
      omega
  have keys := sum_le_sum fun κ (_ : κ ∈ univ) => key κ
  rw [sum_add_distrib, ← mul_sum, sum_ite_mem, univ_inter] at keys
  rw [card_eq_sum_keyPart Z, card_eq_sum_keyPart (image _ _)]
  omega

end RespectsKeys
end MerkleOptimal
