import Shared.Complexity.PermGroups.Action

/-!
# Sims's filter

Any set of generators can be cut down to `n² + 1`. If two generators first move the same point, and move it to the same
place, one of them is replaced by their quotient, which starts to move later.
-/

noncomputable section

namespace PermGroups

open Complexity Equiv Finset

section
variable {V : Type} [Coded V] [Fintype V] [DecidableEq V]

/-- The number of points from the first one that `g` moves to the end. -/
def unsettled (g : Perm V) : ℕ := #{v : V | ∃ u, enc u ≤ enc v ∧ g u ≠ u}

theorem card_le_of_filtered {T : Finset (Perm V)}
    (filtered : ∀ s ∈ T, ∀ t ∈ T, unsettled (s⁻¹ * t) < unsettled t → s = t) :
    #T ≤ Fintype.card V * Fintype.card V + 1 := by
  have exists_first (t : Perm V) : ∃ o : Option (V × V),
      o.elim (t = 1) fun p => t p.1 = p.2 ∧ t p.1 ≠ p.1 ∧ ∀ u, t u ≠ u → enc p.1 ≤ enc u := by
    obtain h | h := t.support.eq_empty_or_nonempty
    · exact ⟨none, Perm.support_eq_empty_iff.1 h⟩
    · obtain ⟨v, hv, least⟩ := exists_min_image t.support (enc : V → Tree) h
      exact ⟨some (v, t v), rfl, Perm.mem_support.1 hv, fun u hu => least u (Perm.mem_support.2 hu)⟩
  choose first spec using exists_first
  refine (card_le_card_of_injOn (t := univ) first (fun _ _ => by simp) fun s hs t ht same => ?_).trans (by simp)
  have hs' := spec s
  have ht' := spec t
  rw [same] at hs'
  generalize first t = o at hs' ht'
  obtain _ | ⟨v, w⟩ := o
  · exact Eq.trans hs' (Eq.symm ht')
  obtain ⟨sv, -, sleast⟩ := hs'
  obtain ⟨tv, moved, tleast⟩ := ht'
  have later {u} (hu : (s⁻¹ * t) u ≠ u) : enc v < enc u := by
    have ne : t u ≠ s u := fun h => hu (by simp [h])
    refine lt_of_le_of_ne ?_ fun h => ne (enc_injective h ▸ tv.trans sv.symm)
    by_cases h : s u = u
    exacts [tleast u (by rwa [h] at ne), sleast u h]
  refine filtered s hs t ht (card_lt_card ⟨fun z hz => ?_, fun sub => ?_⟩)
  · obtain ⟨u, le, hu⟩ := (mem_filter.1 hz).2
    exact mem_filter.2 ⟨mem_univ _, v, (later hu).le.trans le, moved⟩
  · obtain ⟨u, le, hu⟩ := (mem_filter.1 (sub (mem_filter.2 ⟨mem_univ v, v, le_rfl, moved⟩))).2
    exact absurd le (not_le.2 (later hu))

end

theorem closure_replace {A : Type} [Group A] [DecidableEq A] {T : Finset A} {s t : A} (hs : s ∈ T) (ht : t ∈ T)
    (ne : s ≠ t) : Subgroup.closure (↑(insert (s⁻¹ * t) (T.erase t)) : Set A) = Subgroup.closure ↑T := by
  have gen {U : Finset A} {u} (h : u ∈ U) : u ∈ Subgroup.closure (U : Set A) := Subgroup.subset_closure (mem_coe.2 h)
  refine le_antisymm ((Subgroup.closure_le _).2 fun g hg => ?_) ((Subgroup.closure_le _).2 fun g hg => ?_)
  · obtain rfl | hg := mem_insert.1 (mem_coe.1 hg)
    exacts [mul_mem (inv_mem (gen hs)) (gen ht), gen (mem_of_mem_erase hg)]
  · obtain rfl | h := eq_or_ne g t
    · have := mul_mem (gen (mem_insert_of_mem (mem_erase.2 ⟨ne, hs⟩))) (gen (mem_insert_self (s⁻¹ * g) (T.erase g)))
      rwa [mul_inv_cancel_left] at this
    · exact gen (mem_insert_of_mem (mem_erase.2 ⟨h, hg⟩))

variable {α : Type} {e : α → Tree} {V : α → Type} [∀ a, Coded (V a)] [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]

theorem exists_few_generators {S : ∀ a, Finset (Perm (V a))} (hV : Listed e V) (hS : PTime e S) :
    ∃ T : ∀ a, Finset (Perm (V a)), PTime e T ∧ ∀ a, #(T a) ≤ Fintype.card (V a) * Fintype.card (V a) + 1 ∧
      Subgroup.closure (T a : Set (Perm (V a))) = Subgroup.closure ↑(S a) := by
  have small : SmallIf e fun a (T : Finset (Perm (V a))) =>
      #T ≤ #(S a) ∧ Subgroup.closure (T : Set (Perm (V a))) = Subgroup.closure ↑(S a) :=
    (SmallIf.finset_card_le hS.card.pbound (.permutations hV)).mono fun _ _ h => h.1
  obtain ⟨T, hT, done⟩ := small.local_search S
    (fun _ T => ((T ×ˢ T).filter fun p => unsettled (p.1⁻¹ * p.2) < unsettled p.2 ∧ p.1 ≠ p.2).image
      fun p => insert (p.1⁻¹ * p.2) (T.erase p.2))
    (fun _ T => ∑ t ∈ T, unsettled t) hS (by polytime [PDec.enc_le]) (by polytime [PDec.enc_le])
    (fun _ => ⟨le_rfl, rfl⟩) fun a T inv T' move => by
      obtain ⟨⟨s, t⟩, h, rfl⟩ := mem_image.1 move
      simp only [mem_filter, mem_product] at h
      obtain ⟨⟨hs, ht⟩, lt, ne⟩ := h
      refine ⟨⟨(card_insert_le ..).trans ((card_erase_add_one ht).trans_le inv.1),
        (closure_replace hs ht ne).trans inv.2⟩, ?_⟩
      dsimp only
      rw [← add_sum_erase T _ ht]
      by_cases old : s⁻¹ * t ∈ T.erase t
      · rw [insert_eq_of_mem old]; omega
      · rw [sum_insert old]; omega
  refine ⟨T, hT, fun a => ⟨card_le_of_filtered fun s hs t ht lt => ?_, (done a).1.2⟩⟩
  by_contra ne
  exact filter_eq_empty_iff.1 (image_eq_empty.1 (done a).2) (mem_product.2 ⟨hs, ht⟩ : (s, t) ∈ _) ⟨lt, ne⟩

end PermGroups
