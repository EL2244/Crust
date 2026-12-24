import Foundations.Circuit.Boolean

/-! # A small circuit reads few of its inputs -/

noncomputable section
namespace CircuitMinimization
open Pke Finset

variable {α β : Type} [Bits α] [Bits β]

/-- The function w depends only on the bits at the positions in R. -/
def Reads (R : Finset (Idx α)) (w : α → F2) : Prop := ∀ x x', (∀ i ∈ R, bit i x = bit i x') → w x = w x'

theorem Reads.mono {R R' : Finset (Idx α)} {w : α → F2} (h : Reads R w) (sub : R ⊆ R') : Reads R' w :=
  fun x x' same => h x x' fun i hi => same i (sub hi)

/-- Each wire of a circuit depends on the 2n inputs that the gates read, and on at most one more. -/
theorem wires_read_few [DecidableEq (Idx α)] {n : ℕ} {S : Set (α → F2)} (h : Circuit (inputs α) n S) :
    ∃ R : Finset (Idx α), #R ≤ 2 * n ∧ ∀ w ∈ S, ∃ R', #R' ≤ 1 ∧ Reads (R ∪ R') w := by
  induction h with
  | start =>
    refine ⟨∅, le_rfl, ?_⟩
    rintro _ (⟨i, rfl⟩ | ⟨c, rfl⟩)
    exacts [⟨{i}, by simp, fun _ _ same => same i (by simp)⟩, ⟨∅, by simp, fun _ _ _ => rfl⟩]
  | gate op _ ha hb ih =>
    obtain ⟨R, few, reads⟩ := ih
    obtain ⟨A, oneA, readsA⟩ := reads _ ha
    obtain ⟨B, oneB, readsB⟩ := reads _ hb
    refine ⟨R ∪ A ∪ B, by have := card_union_le (R ∪ A) B; have := card_union_le R A; omega, ?_⟩
    rintro w (rfl | hw)
    · exact ⟨∅, by simp, fun x x' same => congrArg₂ op (readsA.mono (fun i => by simp only [mem_union]; tauto) x x' same)
        (readsB.mono (fun i => by simp only [mem_union]; tauto) x x' same)⟩
    · obtain ⟨R', one, h⟩ := reads w hw
      exact ⟨R', one, h.mono fun i => by simp only [mem_union]; tauto⟩

theorem circuit_reads_few {f : α → β} {T : ℕ} (h : HasCirc f T) :
    ∃ R : Finset (Idx α), #R ≤ 2 * T + len β ∧ ∀ j, Reads R fun x => bit j (f x) := by
  classical
  obtain ⟨n, le, S, circuit, outputs⟩ := h
  obtain ⟨R, few, reads⟩ := wires_read_few circuit
  choose R' one reads using fun j => reads _ (outputs j)
  have more : #(univ.biUnion R') ≤ len β :=
    card_biUnion_le.trans ((sum_le_sum fun j _ => one j).trans (by simp [card_idx]))
  exact ⟨R ∪ univ.biUnion R', (card_union_le ..).trans (by omega), fun j => (reads j).mono fun i hi =>
    mem_union.2 ((mem_union.1 hi).imp id fun hi => mem_biUnion.2 ⟨j, mem_univ j, hi⟩)⟩

end CircuitMinimization
