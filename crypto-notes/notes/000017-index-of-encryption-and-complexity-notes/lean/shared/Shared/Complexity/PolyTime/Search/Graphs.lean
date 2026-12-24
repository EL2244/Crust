import Shared.Complexity.PolyTime.Calculus.Matrix

/-! Reachability in a directed graph, sorting, and the best element of a list. -/

noncomputable section

namespace Complexity

universe u v

variable {α : Type u} {e : α → Tree} {ι β : α → Type} [∀ a, Coded (ι a)] [∀ a, Coded (β a)]

/-- An operation that only enlarges subsets of a finite type comes to rest within as many steps as there are elements. -/
theorem iterate_card_fixed {ι : Type} [Fintype ι] {f : Finset ι → Finset ι} (grows : ∀ s, s ⊆ f s) (s : Finset ι) :
    f (f^[Fintype.card ι] s) = f^[Fintype.card ι] s := by
  have key (n) : f (f^[n] s) = f^[n] s ∨ n < (f (f^[n] s)).card := by
    have step (t) : f t = t ∨ t.card < (f t).card :=
      (le_or_gt ..).imp_left fun le => (Finset.eq_of_subset_of_card_le (grows t) le).symm
    induction n with
    | zero => exact (step s).imp_right (Nat.zero_le _).trans_lt
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ih.elim (fun h => .inl (congrArg f h)) fun h => (step _).imp_right (Nat.lt_of_le_of_lt h)
  exact (key _).resolve_right (not_lt.2 (Finset.card_le_univ _))

/-- **Reachability.** -/
@[ptime] theorem PDec.reachable [∀ a, Finite (ι a)] {r : ∀ a, ι a → ι a → Prop} {x y : ∀ a, ι a} (hι : Listed e ι)
    (hr : PDec (ext e fun a => ι a × ι a) fun p => r p.1 p.2.1 p.2.2) (hx : PTime e x) (hy : PTime e y) :
    PDec e fun a => Relation.ReflTransGen (r a) (x a) (y a) := by
  classical
  have := fun a => Fintype.ofFinite (ι a)
  let step (a) (s : Finset (ι a)) : Finset (ι a) := Finset.univ.filter fun y => y ∈ s ∨ ∃ x ∈ s, r a x y
  have mem (a s y) : y ∈ step a s ↔ y ∈ s ∨ ∃ x ∈ s, r a x y := by simp [step]
  have sound (a n) : x a ∈ (step a)^[n] {x a} ∧ ∀ y ∈ (step a)^[n] {x a}, Relation.ReflTransGen (r a) (x a) y := by
    induction n with
    | zero => exact ⟨Finset.mem_singleton_self _, fun y h => Finset.mem_singleton.1 h ▸ .refl⟩
    | succ n ih =>
      simp only [Function.iterate_succ_apply', mem]
      exact ⟨.inl ih.1, fun y h => h.elim (ih.2 y) fun ⟨z, hz, h⟩ => (ih.2 z hz).tail h⟩
  refine PDec.congr (p := fun a => y a ∈ (step a)^[Fintype.card (ι a)] {x a}) (by polytime) fun a =>
    ⟨fun h => ?_, (sound a _).2 _⟩
  generalize y a = y at h
  induction h with
  | refl => exact (sound a _).1
  | tail _ h ih =>
    rw [← iterate_card_fixed fun s y h => (mem a s y).2 (.inl h), mem]
    exact .inr ⟨_, ih, h⟩

/-! ## Sorting -/

variable {l : ∀ a, List (β a)} {r : ∀ a, β a → β a → Prop} [∀ a, DecidableRel (r a)]

@[ptime] protected theorem PTime.insertionSort (hl : PTime e l)
    (hr : PDec (ext e fun a => β a × β a) fun p => r p.1 p.2.1 p.2.2) : PTime e fun a => (l a).insertionSort (r a) := by
  refine .listRec (σ := fun a s => s.insertionSort (r a))
    (f := fun a x s => (s.takeWhile fun y => Decidable.decide ¬r a x y) ++ x :: s.dropWhile fun y => Decidable.decide ¬r a x y)
    (fun a x s => ?_) hl .nil (by polytime) hl.size fun a s hs =>
      (size_enc_of_perm (List.perm_insertionSort _ s)).trans_le (size_enc_le_of_sublist hs.sublist)
  change List.orderedInsert (r a) x (s.insertionSort (r a)) = _
  induction s.insertionSort (r a) with
  | nil => rfl
  | cons y t ih => by_cases h : r a x y <;> simp [List.orderedInsert, h, ih]

/-- The members of a finite set in increasing order. -/
@[ptime] theorem PTime.finsetSort {s : ∀ a, Finset (β a)} [∀ a, LinearOrder (β a)] (hs : PTime e s)
    (hr : PDec (ext e fun a => β a × β a) fun p => p.2.1 ≤ p.2.2) : PTime e fun a => (s a).sort (· ≤ ·) :=
  (PTime.insertionSort (r := fun a (x y : β a) => x ≤ y) hs.sorted hr).congr fun a =>
    List.Perm.eq_of_pairwise (fun _ _ _ _ => le_antisymm) ((s a).pairwise_sort _) (List.pairwise_insertionSort _ _)
      (((List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) (nodup_sorted (s a))).2 (by simp)).trans
        (List.perm_insertionSort _ _).symm)

/-- **The best of polynomially many candidates**, for any linearly ordered score whose comparisons are decided. -/
theorem Listed.exists_argmax [∀ a, Finite (ι a)] [∀ a, Nonempty (ι a)] {K : Type} [LinearOrder K] {f : ∀ a, ι a → K}
    (hι : Listed e ι) (hf : PDec (ext e fun a => ι a × ι a) fun p => f p.1 p.2.1 ≤ f p.1 p.2.2) :
    ∃ i : ∀ a, ι a, PTime e i ∧ ∀ a j, f a j ≤ f a (i a) :=
  PDec.exists_ptime (p := fun a i => ∀ j, f a j ≤ f a i) hι (by polytime) fun a => Finite.exists_max (f a)

end Complexity
