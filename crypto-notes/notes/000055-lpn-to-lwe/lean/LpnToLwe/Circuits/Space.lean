import Shared.Complexity.Math.F2

/-!
# Computing in bounded space

To write programs without naming registers, we describe the content of the registers by the set of functions of the
input that they hold. The bits `A` can be read at any time and are not counted as space.
-/

noncomputable section
namespace LpnToLwe
open Complexity Finset

variable {Y Y' ι K : Type}

/-- After `τ` steps, `S` registers can hold the functions `Z`. A step computes a function of two bits, each of which is
zero, in `A` or in a register, and then forgets what it likes. -/
inductive Holds (A : Set (Y → F2)) (S : ℕ) : ℕ → Finset (Y → F2) → Prop
  | start (τ : ℕ) : Holds A S τ ∅
  | step {τ : ℕ} {Z Z' : Finset (Y → F2)} {a b : Y → F2} (op : F2 → F2 → F2) : Holds A S τ Z →
      a ∈ insert 0 (A ∪ Z) → b ∈ insert 0 (A ∪ Z) → (∀ z ∈ Z', z = (fun y => op (a y) (b y)) ∨ z ∈ Z) → #Z' ≤ S →
      Holds A S (τ + 1) Z'

/-- A program with `S` registers and `τ` steps computes the bits `B` from the bits `A`. -/
def Computes (A : Set (Y → F2)) (S τ : ℕ) (B : Set (Y → F2)) : Prop := ∃ Z, Holds A S τ Z ∧ B ⊆ A ∪ Z

variable {A A' B B' C : Set (Y → F2)} {S S' τ τ' : ℕ} {Z Z' : Finset (Y → F2)}

namespace Holds

theorem card_le (h : Holds A S τ Z) : #Z ≤ S := by cases h <;> simp [*]

theorem subset (h : Holds A S τ Z) (sub : Z' ⊆ Z) : Holds A S τ Z' := by
  cases h with
  | start => rw [subset_empty.1 sub]; exact start _
  | step op h ha hb new card => exact step op h ha hb (fun z hz => new z (sub hz)) ((card_le_card sub).trans card)

theorem mono (h : Holds A S τ Z) (hA : A ⊆ A') (hS : S ≤ S') (hτ : τ ≤ τ') : Holds A' S' τ' Z := by
  induction h generalizing τ' with
  | start => exact start _
  | @step τ Z _ _ _ op _ ha hb new card ih =>
    obtain ⟨t, rfl⟩ : ∃ t, τ' = t + 1 := ⟨τ' - 1, by omega⟩
    have sub : insert 0 (A ∪ Z) ⊆ insert 0 (A' ∪ Z) := Set.insert_subset_insert (Set.union_subset_union_left _ hA)
    exact step op (ih (by omega)) (sub ha) (sub hb) new (card.trans hS)

/-- Keep `Z`, and run a second program on the other registers. -/
theorem union [DecidableEq (Y → F2)] (h : Holds A S τ Z) (h' : Holds (A ∪ Z) S' τ' Z') (room : #Z + S' ≤ S) :
    Holds A S (τ + τ') (Z ∪ Z') := by
  induction h' with
  | start => simpa using h.mono subset_rfl le_rfl (Nat.le_add_right _ _)
  | step op _ ha hb new card ih =>
    rw [Set.union_assoc, ← coe_union] at ha hb
    refine step op ih ha hb (fun z hz => ?_) ((card_union_le _ _).trans (by omega))
    have := new z
    simp only [mem_union] at hz ⊢
    tauto

theorem comp [DecidableEq (Y' → F2)] (h : Holds A S τ Z) (f : Y' → Y) :
    Holds ((· ∘ f) '' A) S τ (Z.image (· ∘ f)) := by
  induction h with
  | start => simpa using start _
  | @step _ Z _ a b op _ ha hb new card ih =>
    have pull {a} (ha : a ∈ insert 0 (A ∪ Z)) : a ∘ f ∈ insert 0 ((· ∘ f) '' A ∪ ↑(Z.image (· ∘ f))) :=
      ha.imp (congrArg (· ∘ f)) (Or.imp (Set.mem_image_of_mem _) (mem_image_of_mem _))
    exact step op ih (pull ha) (pull hb)
      (forall_mem_image.2 fun z hz => (new z hz).imp (congrArg (· ∘ f)) (mem_image_of_mem _))
      (card_image_le.trans card)

end Holds

namespace Computes

theorem of_subset (h : B ⊆ A) : Computes A S τ B := ⟨∅, .start _, h.trans Set.subset_union_left⟩

theorem of_mem {a : Y → F2} (h : a ∈ A) : Computes A S τ {a} := of_subset (Set.singleton_subset_iff.2 h)

theorem mono (h : Computes A S τ B) (hA : A ⊆ A') (hS : S ≤ S') (hτ : τ ≤ τ') (hB : B' ⊆ B) : Computes A' S' τ' B' :=
  h.imp fun _ h => ⟨h.1.mono hA hS hτ, hB.trans (h.2.trans (Set.union_subset_union_left _ hA))⟩

theorem le (h : Computes A S τ B) (hS : S ≤ S') (hτ : τ ≤ τ') : Computes A S' τ' B :=
  h.mono subset_rfl hS hτ subset_rfl

theorem inputs (h : Computes A S τ B) (hA : A ⊆ A') : Computes A' S τ B := h.mono hA le_rfl le_rfl subset_rfl

theorem subset (h : Computes A S τ B) (hB : B' ⊆ B) : Computes A S τ B' := h.mono subset_rfl le_rfl le_rfl hB

theorem congr {f g : Y → F2} (h : Computes A S τ {f}) (e : ∀ y, f y = g y) : Computes A S τ {g} := funext e ▸ h

/-- Run the program on `f y`. -/
theorem comp (h : Computes A S τ B) (f : Y' → Y) : Computes ((· ∘ f) '' A) S τ ((· ∘ f) '' B) := by
  classical
  obtain ⟨Z, holds, sub⟩ := h
  exact ⟨_, holds.comp f, by rw [coe_image, ← Set.image_union]; exact Set.image_mono sub⟩

/-- One step. -/
theorem op (op : F2 → F2 → F2) {a b : Y → F2} (ha : a ∈ insert 0 A) (hb : b ∈ insert 0 A) :
    Computes A 1 1 {fun y => op (a y) (b y)} :=
  ⟨{fun y => op (a y) (b y)}, .step (a := a) (b := b) op (.start 0) (by simpa using ha) (by simpa using hb) (by simp)
    (by simp), by simp⟩

theorem const (c : F2) : Computes A 1 1 {fun _ => c} := op (fun _ _ => c) (.inl rfl) (.inl rfl)

/-- One program after another. -/
theorem trans (h : Computes A S τ B) (h' : Computes (A ∪ B) S' τ' C) : Computes A (S + S') (τ + τ') C := by
  classical
  obtain ⟨Z, holds, sub⟩ := h
  obtain ⟨Z', holds', sub'⟩ := h'.inputs (Set.union_subset Set.subset_union_left sub)
  exact ⟨Z ∪ Z', (holds.mono subset_rfl (Nat.le_add_right _ _) le_rfl).union holds' (by simp [holds.card_le]),
    by rwa [coe_union, ← Set.union_assoc]⟩

/-- The second program may reuse all registers except those that hold the results of the first. -/
theorem andThen {f : ι → Y → F2} {s : Finset ι} (h : Computes A S τ (f '' s)) (h' : Computes (A ∪ f '' s) S' τ' C)
    (room : #s + S' ≤ S) : Computes A S (τ + τ') (f '' s ∪ C) := by
  classical
  obtain ⟨Z, holds, sub⟩ := h
  have kept : f '' s ⊆ A ∪ ↑(Z ∩ s.image f) := fun z hz => (sub hz).imp_right fun h => by simpa using ⟨h, hz⟩
  obtain ⟨Z', holds', sub'⟩ := h'.inputs (Set.union_subset Set.subset_union_left kept)
  have : #(Z ∩ s.image f) ≤ #s := (card_le_card inter_subset_right).trans card_image_le
  refine ⟨_, (holds.subset inter_subset_left).union holds' (by omega), ?_⟩
  rw [coe_union, ← Set.union_assoc]
  exact Set.union_subset (kept.trans Set.subset_union_left) sub'

/-- Many bits, one after another in the same work space. -/
theorem family [Fintype ι] {f : ι → Y → F2} (h : ∀ i, Computes A S τ {f i}) :
    Computes A (Fintype.card ι + S) (Fintype.card ι * τ) (Set.range f) := by
  classical
  suffices ∀ s : Finset ι, Computes A (Fintype.card ι + S) (#s * τ) (f '' s) by simpa using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact of_subset (by simp)
  | insert i s hi ih =>
    rw [card_insert_of_notMem hi, Nat.succ_mul, coe_insert, Set.image_insert_eq, ← Set.union_singleton]
    exact ih.andThen ((h i).inputs Set.subset_union_left) (by simp [card_le_univ])

/-- A loop keeps only its state from one round to the next. -/
theorem iterate [Fintype ι] {state : ℕ → ι → Y → F2} {n : ℕ} (first : Computes A S τ (Set.range (state 0)))
    (next : ∀ t < n, Computes (A ∪ Set.range (state t)) S τ (Set.range (state (t + 1)))) :
    Computes A (Fintype.card ι + S) ((n + 1) * τ) (Set.range (state n)) := by
  induction n with
  | zero => exact first.le (by omega) (by omega)
  | succ n ih =>
    rw [Nat.succ_mul (n + 1)]
    exact (andThen (f := state n) (s := univ) (by simpa using ih fun t ht => next t (by omega))
      (by simpa using next n (by omega)) le_rfl).subset Set.subset_union_right

end Computes
end LpnToLwe
