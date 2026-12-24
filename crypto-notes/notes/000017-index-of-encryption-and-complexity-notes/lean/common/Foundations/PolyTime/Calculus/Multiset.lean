import Foundations.PolyTime.Search.FewConst

/-! Multisets and their codes, and relations among the entries of a list. -/

noncomputable section

namespace Pke.Unif

universe u

open Classical in
/-- The code of a multiset is that of the finite set of its members, each paired with a number. -/
noncomputable instance {β : Type} [Coded β] : Coded (Multiset β) :=
  .comap Multiset.toEnumFinset fun s t h => by rw [← s.map_toEnumFinset_fst, h, t.map_toEnumFinset_fst]

variable {α : Type u} {e : α → Tree} {β : α → Type} [∀ a, Coded (β a)] {l l' : ∀ a, List (β a)}
  {s t : ∀ a, Multiset (β a)}

@[ptime] theorem PDec.isPrefix (hl : PTime e l) (hl' : PTime e l') : PDec e fun a => l a <+: l' a :=
  (PDec.eq hl (hl.length.take hl')).congr fun _ => List.prefix_iff_eq_take
theorem PDec.pairwise {r : ∀ a, β a → β a → Prop} (hl : PTime e l)
    (hr : PDec (ext e fun a => β a × β a) fun p => r p.1 p.2.1 p.2.2) : PDec e fun a => (l a).Pairwise (r a) :=
  PDec.congr (p := fun a => ∀ i j : Fin (l a).length, i.1 < j.1 → r a (l a)[i.1] (l a)[j.1]) (by ptime) fun _ =>
    List.pairwise_iff_get

@[ptime] theorem PTime.multisetCoe (hl : PTime e l) : PTime e fun a => (l a : Multiset (β a)) := by
  classical
  refine PTime.congr (g := fun a => (l a : Multiset (β a)).toEnumFinset)
    (f := fun a => ((l a).toFinset ×ˢ Finset.range (l a).length).filter fun x =>
      x.2 < ((l a).filter fun y => Decidable.decide (y = x.1)).length) (by ptime) fun a => Finset.ext fun x => ?_
  have : ((l a).filter fun y => Decidable.decide (y = x.1)).length = (l a).count x.1 := by
    simp [List.count, List.countP_eq_length_filter, beq_eq_decide]
  have := List.count_le_length (a := x.1) (l := l a)
  have := List.count_pos_iff (a := x.1) (l := l a)
  simp only [Multiset.mem_toEnumFinset, Multiset.coe_count, Finset.mem_filter, Finset.mem_product, List.mem_toFinset,
    Finset.mem_range]
  grind
/-- A computable multiset is the multiset of entries of a computable list. -/
theorem PTime.exists_list (hs : PTime e s) :
    ∃ l : ∀ a, List (β a), PTime e l ∧ s = fun a => (l a : Multiset (β a)) := by
  classical
  have : PTime e fun a => (s a).toEnumFinset := hs
  refine ⟨fun a => (Unif.sorted (s a).toEnumFinset).map Prod.fst, by ptime, funext fun a => ?_⟩
  rw [← Multiset.map_coe, Unif.sorted, Finset.sort_eq, Multiset.map_toEnumFinset_fst]
@[ptime] theorem PTime.multisetZero : PTime e fun a => (0 : Multiset (β a)) := multisetCoe .nil
@[ptime] theorem PTime.multisetAdd (hs : PTime e s) (ht : PTime e t) : PTime e fun a => s a + t a := by
  obtain ⟨_, hl, rfl⟩ := hs.exists_list
  obtain ⟨_, hl', rfl⟩ := ht.exists_list
  exact (hl.append hl').multisetCoe
@[ptime] theorem PTime.multisetCard (hs : PTime e s) : PTime e fun a => (s a).card := by
  obtain ⟨_, hl, rfl⟩ := hs.exists_list
  exact hl.length
@[ptime] theorem PDec.ballMultiset {p : ∀ a, β a → Prop} (hs : PTime e s) (hp : PDec (ext e β) fun x => p x.1 x.2) :
    PDec e fun a => ∀ b ∈ s a, p a b := by
  obtain ⟨_, hl, rfl⟩ := hs.exists_list
  exact .ballList hl hp
theorem PDec.multisetPairwise {r : ∀ a, β a → β a → Prop} (hs : PTime e s) (symm : ∀ a, Std.Symm (r a))
    (hr : PDec (ext e fun a => β a × β a) fun p => r p.1 p.2.1 p.2.2) : PDec e fun a => (s a).Pairwise (r a) := by
  obtain ⟨_, hl, rfl⟩ := hs.exists_list
  exact (PDec.pairwise hl hr).congr fun a => Multiset.pairwise_coe_iff_pairwise
theorem UFew.multisets_const {P : ∀ a, β a → Prop} (h : UFew e P) (k : ℕ) :
    UFew e fun a (s : Multiset (β a)) => s.card ≤ k ∧ ∀ y ∈ s, P a y :=
  ((h.lists_const k).image (f := fun a (l : List (β a)) => (l : Multiset (β a))) (by ptime)).congr fun _ s =>
    ⟨s.inductionOn fun l hl => ⟨l, hl, rfl⟩, by rintro ⟨l, hl, rfl⟩; exact hl⟩

end Pke.Unif
