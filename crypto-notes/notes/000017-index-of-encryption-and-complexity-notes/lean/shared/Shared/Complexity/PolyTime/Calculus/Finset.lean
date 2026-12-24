import Shared.Complexity.PolyTime.Calculus.Types

/-! Polynomial-time rules for finite sets. -/

noncomputable section

namespace Complexity

universe u

variable {α : Type u} {e : α → Tree} {β γ ι : α → Type} [∀ a, Coded (β a)] [∀ a, Coded (γ a)] [∀ a, Coded (ι a)]
variable {s t : ∀ a, Finset (β a)} {n : α → ℕ}

/-- A finite set is computable as soon as some list with the same members is. -/
theorem PTime.finset_of_list (l : ∀ a, List (β a)) (hl : PTime e l) (h : ∀ a x, x ∈ s a ↔ x ∈ l a) : PTime e s := by
  classical
  exact hl.toFinset.congr fun a => Finset.ext fun x => (h a x).trans List.mem_toFinset.symm

/-! ## Predicates on finite sets -/

@[ptime] theorem PDec.mem {x : ∀ a, β a} (hx : PTime e x) (hs : PTime e s) : PDec e fun a => x a ∈ s a :=
  (PDec.memList hx hs.sorted).congr fun _ => mem_sorted.symm
@[ptime] theorem PDec.notMem {x : ∀ a, β a} (hx : PTime e x) (hs : PTime e s) : PDec e fun a => x a ∉ s a :=
  (PDec.mem hx hs).not
@[ptime] theorem PDec.ball {p : ∀ a, β a → Prop} (hs : PTime e s) (hp : PDec (ext e β) fun x => p x.1 x.2) :
    PDec e fun a => ∀ b ∈ s a, p a b := (PDec.ballList hs.sorted hp).congr (by simp)
@[ptime] theorem PDec.bex {p : ∀ a, β a → Prop} (hs : PTime e s) (hp : PDec (ext e β) fun x => p x.1 x.2) :
    PDec e fun a => ∃ b ∈ s a, p a b := (PDec.bexList hs.sorted hp).congr (by simp)
@[ptime] theorem PDec.subset (hs : PTime e s) (ht : PTime e t) : PDec e fun a => s a ⊆ t a :=
  show PDec e fun a => ∀ x ∈ s a, x ∈ t a by ptime
@[ptime] theorem PDec.nonempty (hs : PTime e s) : PDec e fun a => (s a).Nonempty :=
  (PDec.bex (p := fun _ _ => True) hs (.const _)).congr fun _ => by simp [Finset.Nonempty]
@[ptime] theorem PDec.disjoint (hs : PTime e s) (ht : PTime e t) : PDec e fun a => Disjoint (s a) (t a) :=
  PDec.congr (p := fun a => ∀ x ∈ s a, x ∉ t a) (by ptime) fun _ => Finset.disjoint_left

/-! ## Operations on finite sets -/

@[ptime] theorem PTime.empty : PTime e fun a => (∅ : Finset (β a)) := finset_of_list _ .nil (by simp)
@[ptime] theorem PTime.singleton {x : ∀ a, β a} (hx : PTime e x) : PTime e fun a => ({x a} : Finset (β a)) :=
  finset_of_list _ (hx.cons .nil) (by simp)
@[ptime] theorem PTime.card (hs : PTime e s) : PTime e fun a => (s a).card := hs.sorted.length.congr (by simp)
@[ptime] theorem PTime.finsetRange (hn : PTime e n) : PTime e fun a => Finset.range (n a) :=
  finset_of_list _ hn.range (by simp)
@[ptime] theorem PTime.finsetFilter {p : ∀ a, β a → Prop} [∀ a, DecidablePred (p a)] (hs : PTime e s)
    (hp : PDec (ext e β) fun x => p x.1 x.2) : PTime e fun a => (s a).filter (p a) :=
  finset_of_list (fun a => (Complexity.sorted (s a)).filter fun x => Decidable.decide (p a x)) (by ptime) (by simp)
@[ptime] theorem PTime.finsetMap {f : ∀ a, β a ↪ γ a} (hs : PTime e s) (hf : PTime (ext e β) fun x => f x.1 x.2) :
    PTime e fun a => (s a).map (f a) := finset_of_list _ (hs.sorted.map (f := fun a => f a) hf) (by simp)

@[ptime] theorem PTime.toRight {s : ∀ a, Finset (β a ⊕ γ a)} (hs : PTime e s) : PTime e fun a => (s a).toRight :=
  .finset_of_list (fun a => (Complexity.sorted (s a)).filterMap Sum.getRight?) (by ptime) (by simp)
@[ptime] theorem PTime.sprod {t : ∀ a, Finset (γ a)} (hs : PTime e s) (ht : PTime e t) :
    PTime e fun a => s a ×ˢ t a :=
  finset_of_list (fun a => (Complexity.sorted (s a)).flatMap fun x => (Complexity.sorted (t a)).map fun y => (x, y)) (by ptime)
    (by simp)
@[ptime] theorem PTime.iio {i : ∀ a, Fin (n a)} (hi : PTime e i) : PTime e fun a => Finset.Iio (i a) :=
  finset_of_list (fun a => (List.finRange (i a)).map (Fin.castLE (i a).2.le)) (by ptime) fun _ j => by
    simpa using ⟨fun h => ⟨⟨j, h⟩, rfl⟩, fun ⟨k, hk⟩ => hk ▸ k.2⟩
@[ptime] theorem PTime.ioi {i : ∀ a, Fin (n a)} (hn : PTime e n) (hi : PTime e i) :
    PTime e fun a => Finset.Ioi (i a) :=
  PTime.congr (f := fun a => Finset.univ.filter (i a < ·)) (by ptime) fun _ => Finset.ext (by simp)

section
variable [∀ a, DecidableEq (γ a)]
@[ptime] theorem PTime.image {f : ∀ a, β a → γ a} (hs : PTime e s) (hf : PTime (ext e β) fun x => f x.1 x.2) :
    PTime e fun a => (s a).image (f a) := finset_of_list _ (hs.sorted.map hf) (by simp)
@[ptime] theorem PTime.biUnion {f : ∀ a, β a → Finset (γ a)} (hs : PTime e s)
    (hf : PTime (ext e β) fun x => f x.1 x.2) : PTime e fun a => (s a).biUnion (f a) :=
  finset_of_list (fun a => (Complexity.sorted (s a)).flatMap fun x => Complexity.sorted (f a x)) (by ptime) (by simp)
end

section
variable [∀ a, DecidableEq (β a)]
@[ptime] theorem PTime.insert {x : ∀ a, β a} (hx : PTime e x) (hs : PTime e s) :
    PTime e fun a => insert (x a) (s a) := finset_of_list _ (hx.cons hs.sorted) (by simp)
@[ptime] theorem PTime.iic {i : ∀ a, Fin (n a)} (hi : PTime e i) : PTime e fun a => Finset.Iic (i a) :=
  (hi.insert hi.iio).congr fun _ => (Finset.Iio_insert _).symm
@[ptime] theorem PTime.erase {x : ∀ a, β a} (hs : PTime e s) (hx : PTime e x) : PTime e fun a => (s a).erase (x a) :=
  PTime.congr (f := fun a => (s a).filter (· ≠ x a)) (by ptime) fun _ => (Finset.filter_ne' ..).symm
@[ptime] theorem PTime.union (hs : PTime e s) (ht : PTime e t) : PTime e fun a => s a ∪ t a :=
  finset_of_list _ (hs.sorted.append ht.sorted) (by simp)
@[ptime] theorem PTime.inter (hs : PTime e s) (ht : PTime e t) : PTime e fun a => s a ∩ t a :=
  PTime.congr (f := fun a => (s a).filter (· ∈ t a)) (by ptime) fun _ => Finset.filter_mem_eq_inter.symm
@[ptime] theorem PTime.sdiff (hs : PTime e s) (ht : PTime e t) : PTime e fun a => s a \ t a :=
  PTime.congr (f := fun a => (s a).filter (· ∉ t a)) (by ptime) fun _ => Finset.ext (by simp)
@[ptime] theorem PTime.symmDiff (hs : PTime e s) (ht : PTime e t) : PTime e fun a => symmDiff (s a) (t a) :=
  (hs.sdiff ht).union (ht.sdiff hs)
@[ptime] theorem PTime.compl [∀ a, Fintype (β a)] (h : Listed e β) (hs : PTime e s) : PTime e fun a => (s a)ᶜ :=
  (PTime.univ h).sdiff hs
end

/-! ## Collections of subsets -/

@[ptime] theorem PTime.powerset (hs : PTime e s) (bd : PBound e fun a => 2 ^ (s a).card) :
    PTime e fun a => (s a).powerset := by
  classical
  have masks : Listed e fun a => {x // x ∈ s a} → Bool := .tables (.coeFinset hs) (by simpa using bd)
  refine finset_of_list (fun a => (Complexity.allOf ({x // x ∈ s a} → Bool)).map fun f =>
    (s a).filter fun x => ∃ h : x ∈ s a, f ⟨x, h⟩ = true) (by ptime) fun a T => ?_
  simp only [Finset.mem_powerset, List.mem_map, mem_allOf, true_and]
  refine ⟨fun h => ⟨fun x => Decidable.decide (x.1 ∈ T), Finset.ext fun x => ?_⟩, ?_⟩
  · simpa using @h x
  · rintro ⟨f, rfl⟩
    exact Finset.filter_subset _ _

/-- The subsets of a given cardinality can be computed in polynomial time, when `((s a).card + 1) ^ n a` is polynomially bounded. -/
@[ptime] theorem PTime.powersetCard (hn : PTime e n) (hs : PTime e s) (bd : PBound e fun a => ((s a).card + 1) ^ n a) :
    PTime e fun a => (s a).powersetCard (n a) := by
  classical
  have tuples : Listed e fun a => Fin (n a) → {x // x ∈ s a} :=
    .pi (.fin hn) (by ptime) (bd.of_le fun a => by simpa [Nat.card_fun] using Nat.pow_le_pow_left (Nat.le_succ _) _)
  refine finset_of_list (fun a => ((Complexity.allOf (Fin (n a) → {x // x ∈ s a})).map fun f =>
    Finset.univ.image fun i => (f i).1).filter fun T => Decidable.decide (T.card = n a)) (by ptime) fun a T => ?_
  simp only [Finset.mem_powersetCard, List.mem_filter, List.mem_map, mem_allOf, true_and, decide_eq_true_eq]
  refine and_congr_left fun card => ⟨fun h => ?_, ?_⟩
  · let φ := (T.equivFinOfCardEq card).symm
    refine ⟨fun i => ⟨φ i, h (φ i).2⟩, Finset.ext fun x => ?_⟩
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (φ i).2, fun hx => ⟨φ.symm ⟨x, hx⟩, by simp⟩⟩
  · rintro ⟨f, rfl⟩
    exact Finset.image_subset_iff.2 fun i _ => (f i).2

@[ptime] theorem Listed.finset [∀ a, Finite (ι a)] [∀ a, Finite (Finset (ι a))] (h : Listed e ι)
    (bd : PBound e fun a => 2 ^ Nat.card (ι a)) : Listed e fun a => Finset (ι a) := by
  have := fun a => Fintype.ofFinite (ι a)
  exact .of_list ((PTime.univ h).powerset (bd.of_le (by simp))).sorted (by simp)

/-- The subsets of bounded cardinality can be listed in polynomial time. -/
theorem Listed.card_le [∀ a, Fintype (ι a)] {d : α → ℕ} (h : Listed e ι) (hd : PTime e d)
    (bd : PBound e fun a => (Fintype.card (ι a) + 1) ^ d a) : Listed e fun a => {S : Finset (ι a) // S.card ≤ d a} := by
  classical
  have low : PTime e fun a => (Finset.univ : Finset (Fin (d a + 1))).biUnion fun k =>
      (Finset.univ : Finset (ι a)).powersetCard k := by
    refine PTime.biUnion (by ptime) (.powersetCard (by ptime) (by ptime) ?_)
    exact (bd.pull _ ptree_ext).of_le fun p => Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_of_lt_succ p.2.2)
  refine .of_range (φ := fun _ => Subtype.val) (fun _ _ => rfl) low.sorted fun a S => ?_
  simpa [Finset.mem_powersetCard] using
    ⟨fun ⟨k, hk⟩ => hk ▸ Nat.le_of_lt_succ k.2, fun h => ⟨⟨_, Nat.lt_succ_of_le h⟩, rfl⟩⟩

theorem Listed.card_le_const [∀ a, Fintype (ι a)] (h : Listed e ι) (d : ℕ) :
    Listed e fun a => {S : Finset (ι a) // S.card ≤ d} :=
  h.card_le (.const d) (((PTime.fintypeCard h).pbound.add (.const 1)).pow d)

end Complexity
