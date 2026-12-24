import RamLinearTime.Background.Link

/-!
# Finding the phases

The records that pass between two blocks of the same phase have to be listed. If there are too many, we promote the blocks to phases and
cut them up for another round. No record is troublesome in more than one round (Sections 2.3, 5.1 and 5.2).
-/

noncomputable section

namespace RamLinearTime.Certificate

open Finset

open Classical in
/-- The next step to access the cell of step `i`, or `i` itself if there is none. -/
def nextAccess (cell : ℕ → ℕ) (i : ℕ) : ℕ := if h : ∃ j, Link cell i j then h.choose else i

/-- Cut `t` steps into blocks of length `B`. These are the steps that leave a value for a later block (Definition 5.2). -/
def records (cell : ℕ → ℕ) (t B : ℕ) : Finset ℕ := {i ∈ range t | nextAccess cell i < t ∧ i / B ≠ nextAccess cell i / B}

variable {cell : ℕ → ℕ} {t B i j g : ℕ}

theorem nextAccess_eq (link : Link cell i j) : nextAccess cell i = j := by
  have h : ∃ j, Link cell i j := ⟨j, link⟩
  rw [nextAccess, dite_eq_left h, h.choose_spec.right_unique link]

theorem mem_records : i ∈ records cell t B ↔ i < t ∧ nextAccess cell i < t ∧ i / B ≠ nextAccess cell i / B := by
  rw [records, mem_filter, mem_range]

theorem link_of_mem_records (mem : i ∈ records cell t B) : Link cell i (nextAccess cell i) := by
  by_cases h : ∃ j, Link cell i j
  · exact h.elim fun j link => (nextAccess_eq link).symm ▸ link
  · exact absurd (by rw [nextAccess, dite_eq_right h]) (mem_records.1 mem).2.2

/-- **Lemma 5.1.** In round `h` the phases have length `len h` and the blocks have length `len (h + 1)`. In one of `g` rounds, at most
`t / g` records stay within a phase. -/
theorem exists_scale (cell : ℕ → ℕ) (t : ℕ) (pos : 0 < g) (len : ℕ → ℕ) (nested : ∀ h h', h ≤ h' → h' ≤ g → len h' ∣ len h) :
    ∃ h < g, #{i ∈ records cell t (len (h + 1)) | i / len h = nextAccess cell i / len h} * g ≤ t := by
  let troublesome (h : ℕ) := {i ∈ records cell t (len (h + 1)) | i / len h = nextAccess cell i / len h}
  -- Two steps that one partition separates are separated by all the later ones.
  have once {h h' : ℕ} (lt : h < h') (le : h' ∈ range g) : Disjoint (troublesome h) (troublesome h') := by
    obtain ⟨c, eq⟩ := nested (h + 1) h' lt (mem_range.1 le).le
    refine disjoint_left.2 fun i mem mem' => (mem_records.1 (mem_filter.1 mem).1).2.2 ?_
    rw [eq, ← Nat.div_div_eq_div_mul, (mem_filter.1 mem').2, Nat.div_div_eq_div_mul]
  have total : ∑ h ∈ range g, #(troublesome h) ≤ #(range t) := by
    rw [← card_biUnion fun h mem h' mem' ne => (Nat.lt_or_gt_of_ne ne).elim (once · mem') fun lt => (once lt mem).symm]
    exact card_le_card (biUnion_subset.2 fun _ _ => (filter_subset ..).trans (filter_subset ..))
  obtain ⟨h, mem, few⟩ := exists_le_of_sum_le (s := range g) (f := fun h => #(troublesome h) * g) (g := fun _ => t)
    ⟨0, mem_range.2 pos⟩ (by simpa [← sum_mul, mul_comm g t] using Nat.mul_le_mul_right g total)
  exact ⟨h, mem_range.1 mem, few⟩

end RamLinearTime.Certificate
