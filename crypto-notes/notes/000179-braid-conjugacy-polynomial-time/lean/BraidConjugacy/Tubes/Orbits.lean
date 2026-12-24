import BraidConjugacy.Outer.Spec

/-!
# The orbits of the tubes

The first tuple permutes the tubes. We search the orbit of a tube `A` and record, for each tube `B` in it, a short
product of the `fᵢ` that takes `A` to `B`, together with the same product of the `fᵢ'`.
-/

noncomputable section

namespace BraidConjugacy

open Finset Complexity

/-- The two braids of a pair of words. -/
def braids (f : Word × Word) : Braid × Braid := (braid f.1, braid f.2)

namespace Problem

variable {I : Problem} {T : Frame} {A B : Finset ℕ} {γ : Braid × Braid} {β : Braid} {v : Word × Word} {k : ℕ}

/-- The pairs `(f(w), f'(w))` of the values of a word `w` at the two tuples. -/
def pairs (I : Problem) : Subgroup (Braid × Braid) := Subgroup.closure {γ | ∃ f ∈ I.2, braids f = γ}

theorem braids_mem (h : v ∈ I.2) : braids v ∈ I.pairs := Subgroup.subset_closure ⟨v, h, rfl⟩

theorem braid_mem (h : v ∈ I.2) : braid v.1 ∈ I.group := Subgroup.subset_closure ⟨v, h, rfl⟩

theorem fst_mem (h : γ ∈ I.pairs) : γ.1 ∈ I.group :=
  (Subgroup.closure_le (I.group.comap (MonoidHom.fst Braid Braid))).2 (by rintro _ ⟨f, h, rfl⟩; exact braid_mem h) h

/-- A conjugator of the tuples conjugates `f(w)` to `f'(w)` for every word `w`. -/
theorem Conjugator.pair {φ : Braid} (hφ : I.Conjugator φ) (h : γ ∈ I.pairs) : φ * γ.1 = γ.2 * φ := by
  induction h using Subgroup.closure_induction with
  | mem _ h => obtain ⟨f, h, rfl⟩ := h; exact hφ.conj f h
  | one => simp
  | mul _ _ _ _ a b => exact SemiconjBy.mul_right a b
  | inv _ _ a => exact SemiconjBy.inv_right a

/-- `T` is a frame whose tubes the first tuple permutes. -/
structure Permutes (I : Problem) (T : Frame) : Prop where
  valid : T.Valid I.1
  preserved : ∀ f ∈ I.2, braid f.1 ∈ T.preserving I.1

theorem Permutes.group_le (h : I.Permutes T) : I.group ≤ T.preserving I.1 :=
  (Subgroup.closure_le _).2 (by rintro _ ⟨f, hf, rfl⟩; exact h.preserved f hf)

theorem Permutes.smul_mem (h : I.Permutes T) (hβ : β ∈ I.group) (hA : A ∈ T.tubes) : β • A ∈ T.tubes :=
  Frame.MapsTubes.smul_mem_tubes (h.group_le hβ) h.valid h.valid hA

/-! ## The search -/

/-- The pair `v` is a product of fewer than `k` pairs `(fᵢ, fᵢ')`. -/
def IsProduct (I : Problem) (k : ℕ) (v : Word × Word) : Prop :=
  ∃ fs : List (Word × Word), (fs.length < k ∧ ∀ f ∈ fs, f ∈ I.2) ∧ (fs.flatMap (·.1), fs.flatMap (·.2)) = v

theorem IsProduct.mono {k' : ℕ} (h : I.IsProduct k v) (le : k ≤ k') : I.IsProduct k' v :=
  h.imp fun _ h => ⟨⟨h.1.1.trans_le le, h.1.2⟩, h.2⟩

theorem IsProduct.mem (h : I.IsProduct k v) : braids v ∈ I.pairs := by
  obtain ⟨fs, ⟨-, h⟩, rfl⟩ := h
  induction fs with
  | nil => exact one_mem _
  | cons f fs ih =>
    obtain ⟨a, b⟩ := List.forall_mem_cons.1 h
    simpa [braids] using mul_mem (braids_mem a) (ih b)

/-- Adds to the list a product that takes `A` somewhere new, if there is one. -/
def explore (I : Problem) (A : Finset ℕ) (l : List (Word × Word)) : List (Word × Word) :=
  ((I.2.flatMap fun f => l.map fun v => (f.1 ++ v.1, f.2 ++ v.2)).find? fun u =>
    ∀ v ∈ l, braid v.1 • A ≠ braid u.1 • A).toList ++ l

/-- What holds after `k` steps of the search. -/
structure Explored (I : Problem) (A : Finset ℕ) (k : ℕ) (l : List (Word × Word)) : Prop where
  start : ([], []) ∈ l
  product : ∀ v ∈ l, I.IsProduct l.length v
  nodup : (l.map fun v => braid v.1 • A).Nodup
  length_le : l.length ≤ k + 1
  closed : l.length ≤ k → ∀ f ∈ I.2, ∀ v ∈ l, ∃ u ∈ l, braid u.1 • A = braid f.1 • braid v.1 • A

theorem explored (I : Problem) (A : Finset ℕ) (k : ℕ) : I.Explored A k ((I.explore A)^[k] [([], [])]) := by
  induction k with
  | zero => exact ⟨by simp, by simpa using ⟨[], by simp⟩, by simp, by simp, by simp⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply', explore]
    generalize (I.explore A)^[k] [([], [])] = l at ih
    generalize found : List.find? _ _ = o
    obtain _ | u := o
    · refine ⟨ih.start, ih.product, ih.nodup, Nat.le_succ_of_le ih.length_le, fun _ f hf v hv => ?_⟩
      have := List.find?_eq_none.1 found _ (List.mem_flatMap.2 ⟨f, hf, List.mem_map.2 ⟨v, hv, rfl⟩⟩)
      by_contra none
      exact this (decide_eq_true fun u hu e => none ⟨u, hu, by simpa [mul_smul] using e⟩)
    have new := of_decide_eq_true (List.find?_some found :)
    obtain ⟨f, hf, mem⟩ := List.mem_flatMap.1 (List.mem_of_find?_eq_some found)
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 mem
    refine ⟨List.mem_cons_of_mem _ ih.start,
      List.forall_mem_cons.2 ⟨?_, fun v h => (ih.product v h).mono (Nat.le_succ _)⟩,
      List.nodup_cons.2 ⟨fun h => ?_, ih.nodup⟩, Nat.succ_le_succ ih.length_le, fun short => ?_⟩
    · obtain ⟨fs, ⟨lt, h⟩, rfl⟩ := ih.product v hv
      exact ⟨f :: fs, ⟨Nat.succ_lt_succ lt, List.forall_mem_cons.2 ⟨hf, h⟩⟩, rfl⟩
    · obtain ⟨u, hu, e⟩ := List.mem_map.1 h
      exact new u hu e
    · obtain ⟨u, hu, e⟩ := ih.closed (Nat.le_of_succ_le_succ short) f hf v hv
      exact (new u hu (by simpa [mul_smul] using e)).elim

/-- One product for each tube in the orbit of `A`. -/
def transversal (I : Problem) (A : Finset ℕ) : List (Word × Word) := (I.explore A)^[I.1] [([], [])]

theorem explored_transversal (I : Problem) (A : Finset ℕ) : I.Explored A I.1 (I.transversal A) := explored ..

/-- The orbit of the tube `A` under the first tuple. -/
def orbit (I : Problem) (A : Finset ℕ) : Finset (Finset ℕ) := ((I.transversal A).map fun v => braid v.1 • A).toFinset

/-- The product that takes `A` to the tube `B` of its orbit. -/
def path (I : Problem) (A B : Finset ℕ) : Word × Word :=
  ((I.transversal A).find? fun v => braid v.1 • A = B).getD ([], [])

/-- The tube that represents the orbit of `A`. -/
def representative (I : Problem) (A : Finset ℕ) : Finset ℕ := (sorted (I.orbit A)).headD ∅

theorem card_orbit : #(I.orbit A) = (I.transversal A).length := by
  rw [orbit, List.toFinset_card_of_nodup (explored_transversal I A).nodup, List.length_map]

/-- A path has fewer factors than the orbit has tubes. -/
theorem isProduct_path (I : Problem) (A B : Finset ℕ) : I.IsProduct #(I.orbit A) (I.path A B) := by
  rw [card_orbit, path]
  refine (explored_transversal I A).product _ ?_
  generalize found : List.find? _ _ = o
  cases o
  exacts [(explored_transversal I A).start, List.mem_of_find?_eq_some found]

theorem path_mem (I : Problem) (A B : Finset ℕ) : braids (I.path A B) ∈ I.pairs := (isProduct_path I A B).mem

theorem path_smul (h : B ∈ I.orbit A) : braid (I.path A B).1 • A = B := by
  obtain ⟨v, hv, e⟩ := List.mem_map.1 (List.mem_toFinset.1 h)
  rw [path]
  generalize found : List.find? _ _ = o
  cases o
  · exact (List.find?_eq_none.1 found v hv (decide_eq_true e)).elim
  · exact of_decide_eq_true (List.find?_some found :)

theorem self_mem_orbit (I : Problem) (A : Finset ℕ) : A ∈ I.orbit A :=
  List.mem_toFinset.2 (List.mem_map.2 ⟨_, (explored_transversal I A).start, one_smul _ A⟩)

theorem representative_mem (I : Problem) (A : Finset ℕ) : I.representative A ∈ I.orbit A := by
  obtain ⟨B, l, e⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem (mem_sorted.2 (self_mem_orbit I A)))
  rw [← mem_sorted, representative, e]
  exact List.mem_cons_self

/-! ## The search finds the whole orbit -/

namespace Permutes

variable (h : I.Permutes T) (hA : A ∈ T.tubes)
include h hA

theorem orbit_subset : I.orbit A ⊆ T.tubes := fun B hB => path_smul hB ▸ h.smul_mem (fst_mem (path_mem I A B)) hA

/-- A tube with a large orbit has few strands. This is what keeps the recursion polynomial. -/
theorem card_orbit_mul_le : #(I.orbit A) * #A ≤ I.1 :=
  calc _ = ∑ B ∈ I.orbit A, #B := (sum_const_nat fun B hB => by rw [← path_smul hB, card_smul_strands]).symm
    _ ≤ ∑ B ∈ T.tubes, #B := sum_le_sum_of_subset (h.orbit_subset hA)
    _ = _ := h.valid.sum_card_tubes

/-- There are at most `n` tubes, so after `n` steps the search has nothing left to find. -/
theorem smul_mem_orbit (hβ : β ∈ I.group) : β • B ∈ I.orbit A ↔ B ∈ I.orbit A := by
  induction hβ using Subgroup.closure_induction generalizing B with
  | mem _ hf =>
    obtain ⟨f, hf, rfl⟩ := hf
    have few := (Nat.le_mul_of_pos_right _ (Frame.tube_nonempty hA).card_pos).trans (h.card_orbit_mul_le hA)
    have onto : (I.orbit A).image (braid f.1 • ·) = I.orbit A := by
      refine eq_of_subset_of_card_le (image_subset_iff.2 fun B hB => ?_)
        (card_image_of_injective _ (MulAction.injective _)).ge
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hB)
      exact List.mem_toFinset.2 (List.mem_map.2 ((explored_transversal I A).closed (card_orbit ▸ few) f hf v hv))
    conv_lhs => rw [← onto]
    simp
  | one => rw [one_smul]
  | mul _ _ _ _ a b => rw [mul_smul, a, b]
  | inv _ _ a => rw [← a, smul_inv_smul]

theorem orbit_eq (hB : B ∈ I.orbit A) : I.orbit B = I.orbit A := by
  have sub {A B} (hA : A ∈ T.tubes) (hB : B ∈ I.orbit A) : I.orbit B ⊆ I.orbit A := fun C hC =>
    path_smul hC ▸ (h.smul_mem_orbit hA (fst_mem (path_mem I B C))).2 hB
  have tube := h.orbit_subset hA hB
  refine (sub hA hB).antisymm (sub tube ((h.smul_mem_orbit tube (fst_mem (path_mem I A B))).1 ?_))
  rw [braids, path_smul hB]
  exact self_mem_orbit I B

theorem representative_eq (hB : B ∈ I.orbit A) : I.representative B = I.representative A := by
  rw [representative, h.orbit_eq hA hB, representative]

theorem representative_smul (hβ : β ∈ I.group) : I.representative (β • A) = I.representative A :=
  h.representative_eq hA ((h.smul_mem_orbit hA hβ).2 (self_mem_orbit I A))

theorem representative_mem_tubes : I.representative A ∈ T.tubes := h.orbit_subset hA (representative_mem I A)

theorem mem_orbit_representative : A ∈ I.orbit (I.representative A) := by
  rw [h.orbit_eq hA (representative_mem I A)]
  exact self_mem_orbit I A

theorem card_representative : #(I.representative A) = #A := by
  rw [← card_smul_strands _ (I.representative A), path_smul (h.mem_orbit_representative hA)]

end Permutes

end Problem

end BraidConjugacy
