import FeistelBeyondBirthday.Outer.Coincidences
import FeistelBeyondBirthday.Outer.Peeling

/-! # Few coincidences leave many loners

Step 2 of Lemma 12.2; there is no probability here. Two plaintexts that collide in one round come from different entries of the round
before, so collisions need new coincidences in every round. If a set reads at least `m` entries in each of many rounds and there are
few coincidences, then many of its members are alone. -/

noncomputable section
namespace FeistelBeyondBirthday
open Equiv Finset Function

namespace Outer

/-- A graph without isolated vertices has a forest of stars whose leaves are at least half of the vertices. The leaves are a maximal
independent set or its complement. -/
theorem exists_leaves {α : Type} (Γ : SimpleGraph α) (S : Finset α) (neighbour : ∀ a ∈ S, ∃ b, Γ.Adj a b) :
    ∃ A ⊆ S, #S ≤ 2 * #A ∧ ∀ a ∈ A, ∃ b ∉ A, Γ.Adj a b := by
  classical
  obtain ⟨I, hI, largest⟩ := exists_max_image (S.powerset.filter fun I : Finset α => Γ.IsIndepSet I) card ⟨∅, by simp⟩
  simp only [mem_filter, mem_powerset] at hI largest
  by_cases half : #S ≤ 2 * #I
  · exact ⟨I, hI.1, half, fun a ha => (neighbour a (hI.1 ha)).imp fun b adj => ⟨fun hb => hI.2 ha hb adj.ne adj, adj⟩⟩
  · refine ⟨S \ I, sdiff_subset, by have := card_sdiff_add_card_eq_card hI.1; omega, fun a ha => ?_⟩
    obtain ⟨haS, haI⟩ := mem_sdiff.1 ha
    by_contra none
    have free (b) (hb : b ∈ I) : ¬Γ.Adj a b := fun adj => none ⟨b, fun h => (mem_sdiff.1 h).2 hb, adj⟩
    have := largest (insert a I)
      ⟨insert_subset haS hI.1, coe_insert a I ▸ Set.Pairwise.insert hI.2 fun b hb _ => ⟨free b hb, mt .symm (free b hb)⟩⟩
    rw [card_insert_of_notMem haI] at this
    omega

variable {G : Type} [AddCommGroup G] [DecidableEq G] {r : ℕ} (key : Fin r → G → G) (T : Finset (G × G))

/-- The entries that the members of `T` read in round `h`. -/
abbrev entries (h : ℕ) : Finset G := T.image (entry key h)

open Classical in
/-- The entries of round `h` from which some member of `T` goes on to a collision in the next round. -/
def merging (h : ℕ) : Finset G := entries key {x ∈ T | ¬Alone key T (h + 1) x} h

/-- A plaintext collides in the next round, or in the one after that, or else it is a loner. -/
theorem card_entries_le {h : ℕ} (hr : h + 2 < r) :
    #(entries key T h) ≤ #(merging key T h) + #(merging key T (h + 1)) + #(loners key T) := by
  classical
  let second := {x ∈ T | Alone key T (h + 1) x ∧ ¬Alone key T (h + 1 + 1) x}
  have cover : entries key T h ⊆ merging key T h ∪ entries key (second ∪ loners key T) h := image_subset_iff.2 fun x hx => by
    by_cases alone : Alone key T (h + 1) x
    · refine mem_union_right _ (mem_image_of_mem _ ?_)
      by_cases alone' : Alone key T (h + 1 + 1) x
      · exact mem_union_right _ (mem_loners.2 ⟨hx, h + 1, hr, alone, alone'⟩)
      · exact mem_union_left _ (mem_filter.2 ⟨hx, alone, alone'⟩)
    · exact mem_union_left _ (mem_image_of_mem _ (mem_filter.2 ⟨hx, alone⟩))
  have own : #second ≤ #(merging key T (h + 1)) := by
    refine card_le_card_of_injOn (entry key (h + 1)) (fun x hx => ?_) fun x hx x' hx' e => ?_
    · exact mem_image_of_mem _ (mem_filter.2 ((mem_filter.1 hx).imp_right And.right))
    · exact by_contra fun ne => (mem_filter.1 hx').2.1 x (mem_filter.1 hx).1 ne e
  have := (card_le_card cover).trans (card_union_le _ _)
  have : #(entries key (second ∪ loners key T) h) ≤ _ := card_image_le.trans (card_union_le _ _)
  omega

/-- A list of entries for each round in `P`, as one set of pairs. -/
def tagged (P : Finset ℕ) (lists : ℕ → Finset G) : Finset (ℕ × G) := (P.sigma lists).image fun e => (e.1, e.2)

omit [AddCommGroup G] in
theorem mem_tagged {P : Finset ℕ} {lists : ℕ → Finset G} {e : ℕ × G} : e ∈ tagged P lists ↔ e.1 ∈ P ∧ e.2 ∈ lists e.1 :=
  ⟨fun h => by obtain ⟨e, he, rfl⟩ := mem_image.1 h; exact mem_sigma.1 he, fun h => mem_image.2 ⟨⟨e.1, e.2⟩, mem_sigma.2 h, rfl⟩⟩

omit [AddCommGroup G] in
theorem card_tagged (P : Finset ℕ) (lists : ℕ → Finset G) : #(tagged P lists) = ∑ h ∈ P, #(lists h) :=
  (card_image_of_injective _ (Equiv.sigmaEquivProd ℕ G).injective).trans (card_sigma _ _)

/-- There is a separate coincidence for every two merging entries. -/
theorem exists_separate {Q : Finset ℕ} (hQ : ∀ h ∈ Q, h < r) :
    ∃ C ⊆ Q ×ˢ T ×ˢ T, Separate key C ∧ ∑ h ∈ Q, #(merging key T h) ≤ 2 * #C := by
  classical
  -- Two entries of a round are adjacent if members of `T` go on from them to a collision.
  let Γ : SimpleGraph (ℕ × G) :=
    { Adj a b := ∃ h < r, ∃ x ∈ T, ∃ x' ∈ T, x ≠ x' ∧ entry key (h + 1) x = entry key (h + 1) x' ∧
        a = (h, entry key h x) ∧ b = (h, entry key h x')
      symm := ⟨fun a b ⟨h, hr, x, hx, x', hx', ne, next, ha, hb⟩ => ⟨h, hr, x', hx', x, hx, ne.symm, next.symm, hb, ha⟩⟩
      loopless := ⟨fun a ⟨h, hr, x, _, x', _, ne, next, ha, hb⟩ =>
        ne (eq_of_collide_twice hr (Prod.mk.inj (ha.symm.trans hb)).2 next)⟩ }
  obtain ⟨A, sub, half, leaf⟩ := exists_leaves Γ (tagged Q (merging key T)) fun a ha => by
    obtain ⟨x, hx, e⟩ := mem_image.1 (mem_tagged.1 ha).2
    simp only [mem_filter, Alone, not_forall, not_not] at hx
    obtain ⟨hx, x', hx', ne, next⟩ := hx
    exact ⟨_, a.1, hQ _ (mem_tagged.1 ha).1, x, hx, x', hx', ne.symm, next.symm, Prod.ext rfl e.symm, rfl⟩
  have edge (a) (ha : a ∈ A) : ∃ c : Coincidence G, c ∈ Q ×ˢ T ×ˢ T ∧ (c.round, entry key c.round c.mover) = a ∧
      (c.round, entry key c.round c.partner) ∉ A ∧ entry key (c.round + 1) c.mover = entry key (c.round + 1) c.partner := by
    obtain ⟨b, hb, h, -, x, hx, x', hx', -, next, rfl, rfl⟩ := leaf a ha
    exact ⟨(h, x, x'), mem_product.2 ⟨(mem_tagged.1 (sub ha)).1, mem_product.2 ⟨hx, hx'⟩⟩, rfl, hb, next⟩
  choose! c mem source target occur using edge
  refine ⟨A.image c, image_subset_iff.2 mem, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact forall_mem_image.2 occur
  · refine forall_mem_image.2 fun a ha => forall_mem_image.2 fun b hb round same => target b hb ?_
    rwa [same, round, source a ha]
  · refine forall_mem_image.2 fun a ha => forall_mem_image.2 fun b hb round same => congrArg c ?_
    exact (source b hb).symm.trans ((congrArg₂ Prod.mk round same).trans (source a ha))
  · rwa [← card_tagged, card_image_of_injOn fun a ha b hb e => by rw [← source a ha, e, source b hb]]

variable [Fintype G]

/-- The rounds expand: at most `Δ m` plaintexts can stay inside `m ≤ D` entries in each of `J` rounds. -/
def Expands (D Δ : ℝ) (J : ℕ) : Prop :=
  ∀ (m : ℕ) (P : Finset ℕ) (T : Finset (G × G)), 0 < m → m ≤ D → P ⊆ range r → #P = J →
    (∀ h ∈ P, #(entries key T h) ≤ m) → #T ≤ Δ * m

variable {key T} {D Δ : ℝ} {J m n : ℕ} {P : Finset ℕ}

/-- If `T` reads at most `m` entries in each of `J` rounds before round `n`, then from round `n` on it has few merging entries. -/
theorem sum_merging_le (expands : Expands key D Δ J) (few : FewCoincidences key Δ J (J * D)) (hΔ : 0 ≤ Δ) (hJ : 0 < J)
    (hT : T.Nonempty) (hm : 0 < m) (hD : m ≤ D) (hn : n ≤ r) (early : P ⊆ range n) (hP : #P = J)
    (narrow : ∀ h ∈ P, #(entries key T h) ≤ m) : ∑ h ∈ Ico n r, #(merging key T h) ≤ 4 * (J * m) := by
  let L := tagged P (entries key T)
  have rounds : P ⊆ range r := early.trans (range_subset_range.2 hn)
  have low : J ≤ #L := by simpa [L, card_tagged, hP] using sum_le_sum fun h (_ : h ∈ P) => Nat.succ_le_of_lt (hT.image (entry key h)).card_pos
  have high : #L ≤ J * m := by simpa [L, card_tagged, hP] using sum_le_sum narrow
  have inside : T ⊆ confined key L := fun x hx =>
    mem_filter.2 ⟨mem_univ x, fun e he => mem_tagged.2 ⟨(mem_tagged.1 he).1, mem_image_of_mem _ hx⟩⟩
  have small : #(confined key L) ≤ Δ * #L := by
    refine (expands (min m #L) P _ (by omega) (le_trans (Nat.cast_le.2 (min_le_left _ _)) hD) rounds hP fun h hh => ?_).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (min_le_right _ _)) hΔ)
    obtain ⟨x₀, hx₀⟩ := hT
    have same : entries key (confined key L) h ⊆ entries key T h := image_subset_iff.2 fun x hx =>
      (mem_tagged.1 ((mem_filter.1 hx).2 (h, entry key h x₀) (mem_tagged.2 ⟨hh, mem_image_of_mem _ hx₀⟩))).2
    refine (card_le_card same).trans (le_min (narrow h hh) ?_)
    rw [card_tagged]
    exact single_le_sum (f := fun h => #(entries key T h)) (fun _ _ => Nat.zero_le _) hh
  obtain ⟨C, sub, separate, many⟩ := exists_separate key T (Q := Ico n r) fun h hh => (mem_Ico.1 hh).2
  have later : Ico n r ⊆ {h ∈ range r | ∀ e ∈ L, e.1 ≤ h} := fun h hh => mem_filter.2
    ⟨mem_range.2 (mem_Ico.1 hh).2, fun e he => (mem_range.1 (early (mem_tagged.1 he).1)).le.trans (mem_Ico.1 hh).1⟩
  have := few L (fun e he => mem_product.2 ⟨rounds (mem_tagged.1 he).1, mem_univ _⟩) low
    ((Nat.cast_le.2 high).trans (by push_cast; gcongr)) small C
    (sub.trans (product_subset_product later (product_subset_product inside inside))) separate
  omega

omit [Fintype G] in
/-- If moreover `T` reads at least `m` entries in each of `8 J + 1` later rounds, then it has many loners. -/
theorem le_card_loners {Q : Finset ℕ} (merge : ∑ h ∈ Ico n r, #(merging key T h) ≤ 4 * (J * m)) (late : Q ⊆ Ico n (r - 2))
    (hQ : #Q = 8 * J + 1) (wide : ∀ h ∈ Q, m ≤ #(entries key T h)) : m ≤ (8 * J + 1) * #(loners key T) := by
  have late (h) (hh : h ∈ Q) := mem_Ico.1 (late hh)
  have now : ∑ h ∈ Q, #(merging key T h) ≤ ∑ h ∈ Ico n r, #(merging key T h) :=
    sum_le_sum_of_subset fun h hh => mem_Ico.2 (by have := late h hh; omega)
  have next : ∑ h ∈ Q.image (· + 1), #(merging key T h) ≤ ∑ h ∈ Ico n r, #(merging key T h) :=
    sum_le_sum_of_subset (image_subset_iff.2 fun h hh => mem_Ico.2 (by have := late h hh; omega))
  have total := sum_le_sum fun h hh => (wide h hh).trans (card_entries_le key T (by have := late h hh; omega))
  rw [sum_image fun _ _ _ _ => Nat.add_right_cancel] at next
  simp only [sum_add_distrib, sum_const, hQ, smul_eq_mul] at total
  linarith

end Outer

end FeistelBeyondBirthday
