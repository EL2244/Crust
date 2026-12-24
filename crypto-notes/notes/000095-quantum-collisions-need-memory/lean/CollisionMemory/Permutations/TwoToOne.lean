import CollisionMemory.Definitions
import CollisionMemory.Permutations.Bags

/-! # Two-to-one functions -/

namespace CollisionMemory
open Finset
variable {X Y Y' : Type} {f : X → Y}

theorem IsTwoToOne.relabel (h : IsTwoToOne f) {σ : Y → Y'} (injective : σ.Injective) (τ : Equiv.Perm X) :
    IsTwoToOne fun j => σ (f (τ j)) := fun i => by
  obtain ⟨j, ⟨ne, eq⟩, only⟩ := h (τ i)
  obtain ⟨j, rfl⟩ := τ.surjective j
  exact ⟨j, ⟨fun e => ne (congrArg τ e), congrArg σ eq⟩, fun l hl => τ.injective (only _ ⟨τ.injective.ne hl.1, injective hl.2⟩)⟩

theorem isTwoToOne_shuffle (σ : Equiv.Perm Y) (τ : Equiv.Perm X) (f : X → Y) :
    (IsTwoToOne fun j => σ (f (τ j))) ↔ IsTwoToOne f :=
  ⟨fun h => by simpa using h.relabel σ.symm.injective τ.symm, fun h => h.relabel σ.injective τ⟩

/-- A two-to-one function takes each of its values twice. -/
theorem IsTwoToOne.exists_bag_eq [Fintype X] (h : IsTwoToOne f) : ∃ P : Finset Y, bag f = P.val + P.val := by
  classical
  refine ⟨univ.image f, Multiset.ext.2 fun y => ?_⟩
  rw [Multiset.count_add]
  by_cases taken : y ∈ univ.image f
  · rw [Multiset.count_eq_one_of_mem (univ.image f).nodup taken, bag, Multiset.count_map]
    obtain ⟨i, -, rfl⟩ := mem_image.1 taken
    obtain ⟨j, ⟨ne, eq⟩, only⟩ := h i
    refine (congrArg Finset.card (show univ.filter (fun l => f i = f l) = {i, j} from Finset.ext fun l => ?_)).trans (card_pair ne)
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    exact ⟨fun same => or_iff_not_imp_left.2 fun other => only l ⟨Ne.symm other, same⟩, by rintro (rfl | rfl); exacts [rfl, eq]⟩
  · rw [Multiset.count_eq_zero.2 taken]
    exact Multiset.count_eq_zero.2 fun mem => taken (mem_image.2 (Multiset.mem_map.1 mem))

/-- There are two-to-one functions on an even number of positions, so `randomTwoToOne` is what it should be. -/
theorem pr_twoToOne_pos {M : ℕ} [NeZero M] (even : Even M) : 0 < (unif (Fin M → Fin M)).pr IsTwoToOne := by
  obtain ⟨n, hn⟩ := even
  refine pr_unif_pos ⟨fun i => ⟨i.val / 2, by omega⟩, fun i => ⟨⟨i.val + 1 - 2 * (i.val % 2), by omega⟩, ?_, fun j => ?_⟩⟩ <;>
    simp only [IsCollision, ne_eq, Fin.ext_iff] <;> omega

end CollisionMemory
