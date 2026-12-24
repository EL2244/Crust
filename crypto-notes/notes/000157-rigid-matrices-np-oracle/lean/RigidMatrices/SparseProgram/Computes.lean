import Mathlib

/-!
# Linear straight-line programs

An instruction forms `f x + y` from two earlier values, where `f` is one of a given set of operations. We describe a
program by the set of its results. Its size is their number, and programs are combined by taking the union.
-/

noncomputable section

namespace RigidMatrices.SparseProgram

open Finset

variable {V ι : Type} [AddCommMonoid V]

/-- The value can be reached from the inputs within the given depth, passing only through `results`. -/
inductive Reaches (ops : Set (V → V)) (inputs results : Set V) : ℕ → V → Prop
  | zero {t} : Reaches ops inputs results t 0
  | input {t x} : x ∈ inputs → Reaches ops inputs results t x
  | step {t f x y} : f ∈ ops → Reaches ops inputs results t x → Reaches ops inputs results t y →
      f x + y ∈ results → Reaches ops inputs results (t + 1) (f x + y)

/-- A program of the given size and depth computes the outputs from the inputs, and all its results are allowed. -/
def Computes (ops : Set (V → V)) (allowed inputs outputs : Set V) (size depth : ℕ) : Prop :=
  ∃ results : Finset V, #results ≤ size ∧ (∀ x ∈ results, x ∈ allowed) ∧
    ∀ x ∈ outputs, Reaches ops inputs results depth x

variable {ops ops' : Set (V → V)} {U U' A A' B B' C S S' : Set V} {size size' depth depth' : ℕ} {x y : V}

theorem Reaches.mono (h : Reaches ops A S depth x) (hops : ops ⊆ ops') (hA : A ⊆ A') (hS : S ⊆ S')
    (le : depth ≤ depth') : Reaches ops' A' S' depth' x := by
  induction h generalizing depth' with
  | zero => exact .zero
  | input mem => exact .input (hA mem)
  | step op _ _ mem ihx ihy =>
    obtain ⟨t, rfl⟩ : ∃ t, depth' = t + 1 := ⟨depth' - 1, by omega⟩
    exact .step (hops op) (ihx (by omega)) (ihy (by omega)) (hS mem)

theorem Reaches.trans (h : ∀ x ∈ B, Reaches ops A S depth x) (h' : Reaches ops B S depth' y) :
    Reaches ops A S (depth + depth') y := by
  induction h' with
  | zero => exact .zero
  | input mem => exact (h _ mem).mono subset_rfl subset_rfl subset_rfl (Nat.le_add_right ..)
  | step op _ _ mem ihx ihy => exact .step op ihx ihy mem

namespace Computes

theorem mono (h : Computes ops U A B size depth) (hsize : size ≤ size') (hdepth : depth ≤ depth') :
    Computes ops U A B size' depth' :=
  h.imp fun _ h => ⟨h.1.trans hsize, h.2.1, fun x hx => (h.2.2 x hx).mono subset_rfl subset_rfl subset_rfl hdepth⟩

/-- More operations, allowed values and inputs can only help, and outputs can be dropped. -/
theorem relax (h : Computes ops U A B size depth) (hops : ops ⊆ ops') (hU : U ⊆ U') (hA : A ⊆ A') (hB : B' ⊆ B) :
    Computes ops' U' A' B' size depth :=
  h.imp fun _ h => ⟨h.1, fun x hx => hU (h.2.1 x hx), fun x hx => (h.2.2 x (hB hx)).mono hops hA subset_rfl le_rfl⟩

theorem outputs (h : Computes ops U A B size depth) (hB : B' ⊆ B) : Computes ops U A B' size depth :=
  h.relax subset_rfl subset_rfl subset_rfl hB

theorem of_subset (h : B ⊆ A) : Computes ops U A B size depth := ⟨∅, by simp, by simp, fun _ hx => .input (h hx)⟩

theorem zero : Computes ops U A {0} size depth := ⟨∅, by simp, by simp, fun x (hx : x = 0) => hx ▸ .zero⟩

theorem step {f : V → V} (op : f ∈ ops) (hx : x ∈ A) (hy : y ∈ A ∨ y = 0) (allowed : f x + y ∈ U) :
    Computes ops U A {f x + y} 1 1 :=
  ⟨{f x + y}, by simp, by simpa using allowed, forall_eq.2 <|
    .step op (.input hx) (hy.elim .input fun h => by rw [h]; exact .zero) (by simp)⟩

/-- One program after another. -/
theorem trans (h : Computes ops U A B size depth) (h' : Computes ops U B C size' depth') :
    Computes ops U A C (size + size') (depth + depth') := by
  classical
  obtain ⟨S, card, allowed, reaches⟩ := h
  obtain ⟨S', card', allowed', reaches'⟩ := h'
  refine ⟨S ∪ S', (card_union_le ..).trans (by omega), fun x hx => (mem_union.1 hx).elim (allowed x) (allowed' x),
    fun z hz => .trans (B := B) (fun x hx => ?_) ?_⟩
  · exact (reaches x hx).mono subset_rfl subset_rfl (coe_subset.2 subset_union_left) le_rfl
  · exact (reaches' z hz).mono subset_rfl subset_rfl (coe_subset.2 subset_union_right) le_rfl

/-- Programs side by side. -/
theorem parallel [Fintype ι] {part : ι → Set V} {size : ι → ℕ} (h : ∀ i, Computes ops U A (part i) (size i) depth)
    (cover : ∀ x ∈ B, ∃ i, x ∈ part i) : Computes ops U A B (∑ i, size i) depth := by
  classical
  choose S card allowed reaches using h
  refine ⟨univ.biUnion S, card_biUnion_le.trans (sum_le_sum fun i _ => card i), fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨i, -, hx⟩ := mem_biUnion.1 hx
    exact allowed i x hx
  · obtain ⟨i, hx⟩ := cover x hx
    exact (reaches i x hx).mono subset_rfl subset_rfl (coe_subset.2 (subset_biUnion_of_mem S (mem_univ i))) le_rfl

/-- One program for each output. -/
theorem range [Fintype ι] {z : ι → V} (h : ∀ i, Computes ops U A {z i} size depth) :
    Computes ops U A (Set.range z) (Fintype.card ι * size) depth :=
  (parallel (B := Set.range z) h fun _ ⟨i, hi⟩ => ⟨i, hi.symm⟩).mono (by simp) le_rfl

theorem union (h : Computes ops U A B size depth) (h' : Computes ops U A C size' depth) :
    Computes ops U A (B ∪ C) (size + size') depth :=
  (parallel (part := fun b => cond b B C) (size := fun b => cond b size size') (fun b => by cases b <;> assumption)
    fun _ hx => hx.elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩).mono (by simp) le_rfl

/-- A sum of up to `2 ^ t` terms is computed by a balanced tree. -/
theorem sum (identity : id ∈ ops) {f : ι → V → V} {x : ι → V} (op : ∀ i, f i ∈ ops) (input : ∀ i, x i ∈ A)
    (allowed : ∀ I : Finset ι, ∑ i ∈ I, f i (x i) ∈ U) (t : ℕ) (I : Finset ι) (le : #I ≤ 2 ^ t) :
    Computes ops U A {∑ i ∈ I, f i (x i)} (2 * #I - 1) (t + 1) := by
  classical
  induction t generalizing I with
  | zero =>
    obtain rfl | nonempty := I.eq_empty_or_nonempty
    · exact zero
    · obtain ⟨i, rfl⟩ := card_eq_one.1 (le_antisymm le nonempty.card_pos)
      simpa using step (U := U) (op i) (input i) (.inr rfl) (by simpa using allowed {i})
  | succ t ih =>
    by_cases small : #I ≤ 2 ^ t
    · exact (ih I small).mono le_rfl (by omega)
    obtain ⟨J, sub, half⟩ := exists_subset_card_eq (le_of_not_ge small)
    have rest := card_sdiff_add_card_eq_card sub
    have pos := Nat.two_pow_pos t
    have total := allowed I
    rw [← sum_sdiff sub] at total ⊢
    exact (((ih (I \ J) (by omega)).union (ih J half.le)).trans
      (step (f := id) identity (.inl rfl) (.inl (.inr rfl)) total)).mono (by omega) le_rfl

end Computes

end RigidMatrices.SparseProgram
