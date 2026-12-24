import Nechiporuk.RankBound

/-!
# The lower bounds for the table look-up (Section 6.1)

The blocks are the `m` pairs. On each of them the function has a subfunction for every table, which holds `m b` bits and is
identified by `m` accepted inputs.
-/

noncomputable section

namespace Nechiporuk.Storage

open Finset Real

variable {b : ℕ}

/-- The bits of the pair number `j`. -/
def block (j : Word b) : Set (StorageWord b × Fin b) := {i | i.1 = .u j ∨ i.1 = .v j}

theorem block_disjoint (j j' : Word b) : ∀ i ∈ block j, i ∈ block j' → j = j' := by
  rintro ⟨_, i⟩ (⟨⟨⟩⟩ | ⟨⟨⟩⟩) <;> simp [block]

/-- The restriction that sets the address to `j` and the table to `T`. -/
def withTable (j : Word b) (T : Word b → Word b) : StorageWord b × Fin b → Bool
  | (.table u, i) => T u i
  | (_, i) => j i

/-- The assignment that sets the pair to `(u, v)`. -/
def withPair (u v : Word b) : StorageWord b × Fin b → Bool
  | (.u _, i) => u i
  | (_, i) => v i

theorem storageAccess_combine {j u v : Word b} {T : Word b → Word b} :
    storageAccess b (combine (block j) (withTable j T) (withPair u v)) ↔ T u = v := by
  simp [storageAccess, combine_apply, block, withTable, withPair]

theorem logb_card_tables : logb 2 (Fintype.card (Word b → Word b)) = 2 ^ b * b := by
  simp [logb_pow]

/-- Our bound for one block: the pairs `(u, T u)` identify the table. -/
theorem le_reads_block {K : Type} [Field K] (P : ArithmeticProgram K _) (computes : ∀ x, P.value x ≠ 0 ↔ storageAccess b x)
    (j : Word b) : 0.27 * b * √(2 ^ b) - 1 ≤ P.reads (block j) := by
  refine le_of_eq_of_le ?_ <| P.le_reads_of_identifies computes (block j) (withTable j) (fun T u => withPair u (T u))
    (fun _ _ => storageAccess_combine.2 rfl) fun T T' h => (funext fun u => storageAccess_combine.1 (h u)).le
  have card : (Fintype.card (Word b) : ℝ) = 2 ^ b := by simp
  rw [edgesNeeded, logb_card_tables, card]
  linear_combination -0.27 * b * div_sqrt (x := 2 ^ b)

/-- Nechiporuk's count for one block: different tables give different subfunctions. -/
theorem le_logb_subfunctionCount (j : Word b) : 2 ^ b * b ≤ logb 2 (subfunctionCount (storageAccess b) (block j)) := by
  have count : (Set.univ : Set (Word b → Word b)).ncard ≤ subfunctionCount (storageAccess b) (block j) :=
    Set.ncard_le_ncard_of_injOn (fun T y => storageAccess b (combine (block j) (withTable j T) y)) (fun T _ => ⟨_, rfl⟩)
      (fun T _ T' _ h => funext fun u => storageAccess_combine.1 <|
        (congrFun h (withPair u (T' u))).mpr (storageAccess_combine.2 rfl)) (Set.finite_range _)
  rw [Set.ncard_univ, Nat.card_eq_fintype_card] at count
  rw [← logb_card_tables]
  exact logb_le_logb_of_le one_lt_two (Nat.cast_pos.2 Fintype.card_pos) (Nat.cast_le.2 count)

/-- Nechiporuk's bound for the look-up is at least m (√(m b) - 1). -/
theorem exists_le_nechiporukSum (pos : 0 < b) : ∃ Y : Fin (2 ^ b) → Set _,
    DisjointBlocks Y ∧ 2 ^ b * (√(2 ^ b * b) - 1) ≤ nechiporukSum (storageAccess b) Y := by
  let pair : Fin (2 ^ b) ≃ Word b := Fintype.equivOfCardEq (by simp)
  refine ⟨fun k => block (pair k), ⟨fun k => ⟨(.u (pair k), ⟨0, pos⟩), .inl rfl⟩, fun k k' ne => ?_⟩, ?_⟩
  · exact Set.disjoint_left.2 fun i hk hk' => ne (pair.injective (block_disjoint _ _ i hk hk'))
  · calc 2 ^ b * (√(2 ^ b * b) - 1) = ∑ _k : Fin (2 ^ b), (√(2 ^ b * b) - 1) := by simp [mul_sub]
      _ ≤ _ := sum_le_sum fun k _ => sub_le_sub_right (sqrt_le_sqrt (le_logb_subfunctionCount _)) 1

end Nechiporuk.Storage
