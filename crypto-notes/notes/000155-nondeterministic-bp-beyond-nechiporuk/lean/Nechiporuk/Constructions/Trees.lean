import Nechiporuk.Constructions.Calculus

/-!
# Out-trees and in-trees

An out-tree reads some quantity `p` of the input, and leads from its root to the leaf for the value of `p`. An in-tree has
the same edges reversed. Trees for larger quantities are made by attaching trees to the leaves of another.
-/

noncomputable section

namespace Nechiporuk

open Finset Classical

variable {ι P Q : Type} {c d : ℕ}

/-- The quantity `p` has an out-tree and an in-tree with at most `c` labelled edges each. -/
structure Readable (p : (ι → Bool) → P) (c : ℕ) : Prop where
  outTree {β : Type} {A : Set (Counts ι β)} (leaf : P → Counts ι β) :
    (∀ a, leaf a ∈ A) → Builds A {fun x => leaf (p x) x} c
  inTree {β : Type} {A : Set (Counts ι β)} {root : Counts ι β} :
    root ∈ A → Builds A (Set.range fun a x => if p x = a then root x else 0) c

namespace Readable

variable {p : (ι → Bool) → P}

theorem mono (h : Readable p c) (le : c ≤ d) : Readable p d :=
  ⟨fun leaf mem => (h.outTree leaf mem).mono le, fun mem => (h.inTree mem).mono le⟩

/-- An in-tree for each of several roots. -/
theorem inTrees (h : Readable p c) {β R : Type} [Fintype R] {A : Set (Counts ι β)} {root : R → Counts ι β}
    (mem : ∀ r, root r ∈ A) :
    Builds A (⋃ r, Set.range fun a x => if p x = a then root r x else 0) (Fintype.card R * c) :=
  (Builds.iUnion fun r => h.inTree (mem r)).mono (by simp)

/-- One variable is read by two edges. -/
theorem bit (i : ι) : Readable (fun x => x i) 2 where
  outTree _ mem := (Builds.tests (fun _ => i) id mem).congr fun x => by cases x i <;> simp
  inTree mem := Builds.range (s := 1) fun σ : Bool =>
    (Builds.tests (fun _ : Unit => i) (fun _ => σ) fun _ => mem).congr (by simp)

variable [Fintype P] [Fintype Q]

theorem const (a : P) : Readable (fun _ : ι → Bool => a) 0 where
  outTree _ mem := .of_mem (mem a)
  inTree mem := Builds.range (s := 0) fun a' : P => by
    by_cases h : a = a'
    · simpa [h] using Builds.of_mem mem
    · simpa [h] using Builds.sum fun _ : Empty => mem

/-- Read `p`, and then a quantity that depends on the value found. -/
theorem bind {q : P → (ι → Bool) → Q} (hp : Readable p c) (hq : ∀ a, Readable (q a) d) :
    Readable (fun x => q (p x) x) (c + Fintype.card P * d) where
  outTree leaf mem :=
    ((Builds.range fun a => (hq a).outTree leaf mem).trans (hp.outTree _ Set.mem_range_self)).mono (add_comm _ _).le
  inTree mem := by
    have leaves := (hp.inTree mem).trans (.iUnion fun a => (hq a).inTree (Set.mem_range_self a))
    refine (leaves.trans (.range (s := 0) fun b => ?_)).mono (by simp)
    refine (Builds.sum fun a => Set.mem_iUnion_of_mem a (Set.mem_range_self b)).congr fun x => ?_
    rw [Fintype.sum_eq_single (p x) fun a ne => by simp [ne.symm]]
    simp

/-- Leaves can be merged for free. -/
theorem map (hp : Readable p c) (φ : P → Q) : Readable (fun x => φ (p x)) c := hp.bind fun a => const (φ a)

/-- The complete tree on `n` bits, each of which is read at cost `c`. -/
theorem word {n : ℕ} {u : (ι → Bool) → Fin n → Bool} (h : ∀ i, Readable (u · i) c) : Readable u (2 ^ n * c) := by
  induction n with
  | zero => exact Subsingleton.elim (fun _ => default) u ▸ (const default).mono (Nat.zero_le _)
  | succ n ih =>
    have tree := (ih (u := fun x => Fin.tail (u x)) fun i => h i.succ).bind fun rest =>
      (h 0).map fun first => (Fin.cons first rest : Fin (n + 1) → Bool)
    simpa [pow_succ, mul_two, add_mul] using tree

end Readable

end Nechiporuk
