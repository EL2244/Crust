import MirrorTheory.Systems.Rigid
/-!
# Largest sets first

The theorems on random sets want the sets numbered from 1 by decreasing size. Renaming the sets, and dropping the empty ones,
changes neither the distribution of a throw nor a sum over the sets.
-/
noncomputable section
open Finset

namespace MirrorTheory.Glued
variable {G V ι : Type} [Fintype V]

/-- A numbering of the non-empty sets from `1` to `k'` by decreasing size. The first `k` have at least two points. -/
structure Numbering (X : Glued G V ι) where
  k : ℕ
  k' : ℕ
  /-- The number of the set that contains a point. -/
  rank : V → Fin (k' + 1)
  rank_ne_zero : ∀ a, (rank a : ℕ) ≠ 0
  rank_eq_iff : ∀ a b, rank a = rank b ↔ X.part a = X.part b
  k_le : k ≤ k'
  large : ∀ j ∈ Icc 1 k, 2 ≤ #{a | (rank a : ℕ) = j}
  single : ∀ j ∈ Ioc k k', #{a | (rank a : ℕ) = j} = 1
  sorted : ∀ i ≤ k', ∀ j ∈ Ico 1 i, #{a | (rank a : ℕ) = i} ≤ #{a | (rank a : ℕ) = j}

theorem exists_sorted_list (s : Finset ι) (f : ι → ℕ) :
    ∃ l : List ι, l.Nodup ∧ (∀ j, j ∈ l ↔ j ∈ s) ∧ l.Pairwise fun i j => f j ≤ f i :=
  ⟨s.toList.mergeSort fun i j => f j ≤ f i, (List.mergeSort_perm _ _).nodup_iff.2 s.nodup_toList, by simp, by
    simpa using List.pairwise_mergeSort (le := fun i j => decide (f j ≤ f i)) (by grind) (by grind) s.toList⟩

theorem nonempty_numbering (X : Glued G V ι) : Nonempty X.Numbering := by
  classical
  obtain ⟨l, nodup, mem, sorted⟩ := exists_sorted_list (univ.image X.part) fun j => #(X.points j)
  have lt (a : V) : l.idxOf (X.part a) < l.length := List.idxOf_lt_length_of_mem ((mem _).2 (by simp))
  let size (j : ℕ) : ℕ := #{a | l.idxOf (X.part a) + 1 = j}
  have size_eq {j : ℕ} (hj : j < l.length) : size (j + 1) = #(X.points l[j]) := by
    refine congrArg card (filter_congr fun a _ => ?_)
    rw [Nat.add_right_cancel_iff, ← nodup.getElem_inj_iff (hi := lt a) (hj := hj), List.getElem_idxOf]
  have size_pos {j : ℕ} (hj : j < l.length) : 0 < size (j + 1) := by
    obtain ⟨a, -, ha⟩ := mem_image.1 ((mem _).1 (List.getElem_mem hj))
    exact size_eq hj ▸ card_pos.2 ⟨a, mem_points.2 ha⟩
  have size_anti {i j : ℕ} (hi : i < l.length) (hj : j ≤ i) : size (i + 1) ≤ size (j + 1) := by
    obtain rfl | hj := hj.eq_or_lt
    · rfl
    · rw [size_eq hi, size_eq (hj.trans hi)]
      exact List.pairwise_iff_getElem.1 sorted j i _ _ hj
  have last : size (l.length + 1) < 2 := by simp [size, fun a => (lt a).ne]
  have cut : ∃ k, size (k + 1) < 2 := ⟨_, last⟩
  refine ⟨Nat.find cut, l.length, fun a => ⟨l.idxOf (X.part a) + 1, Nat.succ_lt_succ (lt a)⟩, by simp, fun a b => ?_,
    Nat.find_min' cut last, ?_, ?_, ?_⟩
  · simpa using List.idxOf_inj ((mem _).2 (by simp))
  · rintro (_ | j) hj
    exacts [by simp at hj, not_lt.1 (Nat.find_min cut (mem_Icc.1 hj).2)]
  · rintro (_ | j) hj
    · simp at hj
    obtain ⟨after, before⟩ := mem_Ioc.1 hj
    exact le_antisymm (Nat.le_of_lt_succ ((size_anti before (by omega)).trans_lt (Nat.find_spec cut))) (size_pos before)
  · intro i hi j hj
    obtain ⟨pos, before⟩ := mem_Ico.1 hj
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' pos
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ i by omega)
    exact size_anti hi (by omega)

/-- A sum over the sets is a sum over the points, so it does not depend on the names of the sets. -/
theorem sum_fibers [DecidableEq ι] {t : Finset ι} {part : V → ι} (mem : ∀ a, part a ∈ t) {f : Finset V → ℝ} (hf : f ∅ = 0) :
    ∑ j ∈ t, f {a | part a = j} = ∑ b, f {a | part a = part b} / #{a | part a = part b} := by
  rw [← sum_fiberwise_of_maps_to' (fun a _ => mem a) fun j => f {a | part a = j} / #{a | part a = j}]
  refine sum_congr rfl fun j _ => ?_
  generalize ({a | part a = j} : Finset V) = A
  obtain rfl | hA := A.eq_empty_or_nonempty
  · simp [hf]
  · rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hA.card_pos.ne')]

namespace Numbering
variable {X : Glued G V ι} (O : X.Numbering)

/-- The points of the set with the number `j`. -/
def block (j : ℕ) : Finset V := {a | (O.rank a : ℕ) = j}

@[simp] theorem mem_block {a : V} {j : ℕ} : a ∈ O.block j ↔ (O.rank a : ℕ) = j := by simp [block]

theorem rank_mem (a : V) : (O.rank a : ℕ) ∈ Icc 1 O.k' := mem_Icc.2 ⟨Nat.pos_of_ne_zero (O.rank_ne_zero a), (O.rank a).is_le⟩

/-- The same rigid sets under their new names. -/
def glued : Glued G V (Fin (O.k' + 1)) := ⟨O.rank, X.offset⟩

theorem pr_throw [Group G] [Finite G] [Finite ι] (Q : (V → G) → Prop) :
    ((unif (Fin (O.k' + 1) → G)).pr fun g => Q (O.glued.throw g)) = (unif (ι → G)).pr fun g => Q (X.throw g) := by
  choose rep hrep using fun j : Set.range X.part => j.2
  have restrict {κ : Type} [Finite κ] {name : Set.range X.part → κ} (h : name.Injective) :
      ((unif (κ → G)).pr fun g => Q fun a => g (name ⟨X.part a, a, rfl⟩) * X.offset a) =
        (unif (Set.range X.part → G)).pr fun g => Q fun a => g ⟨X.part a, a, rfl⟩ * X.offset a := by
    rw [unif_fun, unif_fun, Law.iid, Law.iid, ← Law.pi_map_comp (fun _ => unif G) h]
    rfl
  refine Eq.trans ?_ ((restrict (name := O.rank ∘ rep) fun i j e => ?_).trans (restrict Subtype.val_injective).symm)
  · simp only [Function.comp, fun a => (O.rank_eq_iff _ a).2 (hrep ⟨X.part a, a, rfl⟩)]
    rfl
  · exact Subtype.ext (by simpa only [hrep] using (O.rank_eq_iff _ _).1 e)

variable [DecidableEq ι]

theorem block_rank (a : V) : O.block (O.rank a) = X.points (X.part a) := by
  ext b
  rw [mem_block, mem_points, Fin.val_inj, O.rank_eq_iff]

theorem exists_of_large {j : ℕ} (hj : j ∈ Icc 1 O.k) : ∃ a, O.rank a = j ∧ 2 ≤ #(X.points (X.part a)) := by
  have large : 2 ≤ #(O.block j) := O.large j hj
  obtain ⟨a, ha⟩ := card_pos.1 (Nat.zero_lt_of_lt large)
  obtain rfl := O.mem_block.1 ha
  exact ⟨a, rfl, O.block_rank a ▸ large⟩

variable [Fintype ι]

theorem sum_blocks (f : Finset V → ℝ) (hf : f ∅ = 0) : ∑ j ∈ Icc 1 O.k', f (O.block j) = ∑ j, f (X.points j) := calc
  _ = ∑ a, f (O.block (O.rank a)) / #(O.block (O.rank a)) := sum_fibers O.rank_mem hf
  _ = _ := by simp only [block_rank]; exact (sum_fibers (fun _ => mem_univ _) hf).symm

theorem sum_large_blocks (f : Finset V → ℝ) :
    ∑ j ∈ Icc 1 O.k, f (O.block j) = ∑ j with 2 ≤ #(X.points j), f (X.points j) := by
  rw [sum_filter, ← O.sum_blocks (fun A => if 2 ≤ #A then f A else 0) (by simp), ← sum_filter]
  refine sum_congr (Finset.ext fun j => ?_) fun _ _ => rfl
  have large : j ∈ Icc 1 O.k → 2 ≤ #(O.block j) := O.large j
  have single : j ∈ Ioc O.k O.k' → #(O.block j) = 1 := O.single j
  have := O.k_le
  rw [mem_filter]
  simp only [mem_Icc, mem_Ioc] at large single ⊢
  omega

end Numbering
end MirrorTheory.Glued
