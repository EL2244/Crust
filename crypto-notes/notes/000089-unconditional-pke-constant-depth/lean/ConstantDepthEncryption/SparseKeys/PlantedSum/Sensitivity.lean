import Shared.Complexity.Boolean.DecisionTree

/-!
# Which switches affect a function

Here `f` is a Boolean function of a setting of switches, and a setting is the set of the switches that are on. A switch *affects*
`f` if, for some setting of the other switches, it changes the value.

The main result is Step 5 of Section 12.4: a shallow decision tree has few sets of `k` switches that all affect it.
-/

noncomputable section

namespace ConstantDepthEncryption

open Complexity Finset

variable {V ι : Type} [DecidableEq V] [DecidableEq ι] {f : Finset V → Bool} {S T W : Finset V}

/-- With all other switches off, every switch of `S` affects `f`. -/
def FullySensitive (f : Finset V → Bool) (S : Finset V) : Prop := ∀ v ∈ S, ∃ T ⊆ S, f (T.erase v) ≠ f T

open Classical in
/-- The switches of `W` that affect `f` when those outside `W` are off. -/
def sensitiveSet (W : Finset V) (f : Finset V → Bool) : Finset V := {v ∈ W | ∃ T ⊆ W, f (T.erase v) ≠ f T}

theorem mem_sensitiveSet {v : V} : v ∈ sensitiveSet W f ↔ v ∈ W ∧ ∃ T ⊆ W, f (T.erase v) ≠ f T := by
  simp only [sensitiveSet, mem_filter]

theorem sensitiveSet_subset : sensitiveSet W f ⊆ W := fun _ h => (mem_sensitiveSet.1 h).1

theorem FullySensitive.sensitiveSet_eq (h : FullySensitive f W) : sensitiveSet W f = W :=
  sensitiveSet_subset.antisymm fun v hv => mem_sensitiveSet.2 ⟨hv, h v hv⟩

theorem FullySensitive.congr {g : Finset V → Bool} (h : FullySensitive f S) (eq : ∀ T ⊆ S, f T = g T) : FullySensitive g S :=
  fun v hv => (h v hv).imp fun T ⟨sub, ne⟩ => ⟨sub, by rwa [← eq T sub, ← eq _ ((erase_subset v T).trans sub)]⟩

/-- The switches may be renamed. -/
theorem FullySensitive.image {f : Finset ι → Bool} {name : V → ι} (inj : Function.Injective name)
    (h : FullySensitive (fun T => f (T.image name)) S) : FullySensitive f (S.image name) :=
  forall_mem_image.2 fun v hv =>
    let ⟨T, sub, ne⟩ := h v hv
    ⟨T.image name, image_subset_image sub, by rwa [← image_erase inj]⟩

/-- The switches that do not affect `f` can be turned off, one after another. -/
theorem apply_inter_sensitiveSet (f : Finset V → Bool) (sub : T ⊆ W) : f (T ∩ sensitiveSet W f) = f T := by
  induction T using Finset.strongInduction with | _ T ih =>
  by_cases all : T ⊆ sensitiveSet W f
  · rw [inter_eq_left.2 all]
  obtain ⟨v, on, idle⟩ := not_subset.1 all
  calc f (T ∩ sensitiveSet W f) = f (T.erase v ∩ sensitiveSet W f) := congrArg f (by grind)
    _ = f (T.erase v) := ih _ (erase_ssubset on) ((erase_subset v T).trans sub)
    _ = f T := not_not.1 fun ne => idle (mem_sensitiveSet.2 ⟨sub on, T, sub, ne⟩)

/-- So a function is fully sensitive on the set of the switches that affect it. -/
theorem fullySensitive_sensitiveSet : FullySensitive f (sensitiveSet W f) := fun v affects => by
  obtain ⟨-, T, sub, ne⟩ := mem_sensitiveSet.1 affects
  refine ⟨T ∩ sensitiveSet W f, inter_subset_right, ?_⟩
  rwa [← erase_inter, apply_inter_sensitiveSet f sub, apply_inter_sensitiveSet f ((erase_subset v T).trans sub)]

@[simp] theorem sensitiveSet_const (b : Bool) : (sensitiveSet W fun _ => b) = ∅ := by simp [sensitiveSet]

/-- A switch that affects a gate with two inputs affects one of the inputs. -/
theorem card_sensitiveSet_gate_le (gate : Bool → Bool → Bool) (f g : Finset V → Bool) :
    #(sensitiveSet W fun T => gate (f T) (g T)) ≤ #(sensitiveSet W f) + #(sensitiveSet W g) := by
  refine (card_le_card fun v affects => ?_).trans (card_union_le _ _)
  obtain ⟨mem, T, sub, ne⟩ := mem_sensitiveSet.1 affects
  by_cases same : f (T.erase v) = f T
  · exact mem_union_right _ (mem_sensitiveSet.2 ⟨mem, T, sub, fun eq => ne (by rw [same, eq])⟩)
  · exact mem_union_left _ (mem_sensitiveSet.2 ⟨mem, T, sub, same⟩)

/-! ## Decision trees -/

/-- Let `read T` be the switches that a decision tree for `f` reads on the setting `T`. If all switches of `S` affect `f`, and we
know only some of them, then the tree reads one of the others on a setting of those that we know. -/
theorem FullySensitive.exists_read {read : Finset V → Finset V} {known : Finset V} (h : FullySensitive f S)
    (decides : ∀ T T', (∀ v ∈ read T, v ∈ T' ↔ v ∈ T) → f T' = f T) (part : known ⊂ S) :
    ∃ v ∈ known.powerset.biUnion read, v ∈ S ∧ v ∉ known := by
  by_contra! never
  have blind (T : Finset V) (sub : T ⊆ S) : f T = f (T ∩ known) := decides _ _ fun v hv => by
    have := never v (mem_biUnion.2 ⟨_, mem_powerset.2 inter_subset_right, hv⟩)
    grind
  obtain ⟨v, mem, unknown⟩ := exists_of_ssubset part
  obtain ⟨T, sub, ne⟩ := h v mem
  rw [blind T sub, blind _ ((erase_subset v T).trans sub)] at ne
  exact ne (congrArg f (by grind))

/-- **Counting.** A decision tree of depth `D` is fully sensitive on at most `(2 ^ k D) ^ k` sets of size `k`. It has to stumble
on one member of such a set after another, and each time there are at most `2 ^ k D` candidates. -/
theorem few_fullySensitive {f : (V → Bool) → Bool} {D : ℕ} (tree : HasDecisionTree f D) (k : ℕ) :
    ∃ sets : Finset (Finset V), #sets ≤ (2 ^ k * D) ^ k ∧ ∀ S, #S = k → FullySensitive (fun T => f (· ∈ T)) S → S ∈ sets := by
  choose read short decides using fun T : Finset V => tree.exists_certificate (· ∈ T)
  -- After `j` steps we have a short list that contains `j` members of every such set.
  have parts (j : ℕ) (le : j ≤ k) : ∃ sets : Finset (Finset V), #sets ≤ (2 ^ k * D) ^ j ∧
      ∀ S, #S = k → FullySensitive (fun T => f (· ∈ T)) S → ∃ known ∈ sets, known ⊆ S ∧ #known = j := by
    induction j with
    | zero => exact ⟨{∅}, by simp⟩
    | succ j ih =>
      obtain ⟨sets, few, found⟩ := ih (by omega)
      -- Extend each entry of the list by each switch that the tree reads on some setting of that entry.
      refine ⟨{known ∈ sets | #known = j}.biUnion fun known => (known.powerset.biUnion read).image (insert · known), ?_, ?_⟩
      · refine (card_biUnion_le_card_mul _ _ (2 ^ k * D) fun known mem => ?_).trans
          (Nat.mul_le_mul_right _ ((card_filter_le _ _).trans few))
        calc _ ≤ #known.powerset * D := card_image_le.trans (card_biUnion_le_card_mul _ _ D fun T _ => short T)
          _ ≤ 2 ^ k * D := by rw [card_powerset, (mem_filter.1 mem).2]; gcongr <;> omega
      · intro S size sensitive
        obtain ⟨known, mem, sub, count⟩ := found S size sensitive
        obtain ⟨v, isRead, inS, new⟩ := sensitive.exists_read (read := read)
          (fun T T' same => decides T _ (by simpa using same)) (sub.ssubset_of_ne (by rintro rfl; omega))
        exact ⟨insert v known, mem_biUnion.2 ⟨known, mem_filter.2 ⟨mem, count⟩, mem_image_of_mem _ isRead⟩,
          insert_subset inS sub, by rw [card_insert_of_notMem new, count]⟩
  obtain ⟨sets, few, found⟩ := parts k le_rfl
  refine ⟨sets, few, fun S size sensitive => ?_⟩
  obtain ⟨known, mem, sub, count⟩ := found S size sensitive
  rwa [← eq_of_subset_of_card_le sub (by omega)]

end ConstantDepthEncryption
