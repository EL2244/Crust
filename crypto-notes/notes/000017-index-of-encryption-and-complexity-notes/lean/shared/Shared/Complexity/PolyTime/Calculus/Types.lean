import Shared.Complexity.Math.Counting
import Shared.Complexity.PolyTime.Calculus.Table

/-! Rules concerning listed types, bounded types and tuples. -/

noncomputable section

namespace Complexity

universe u v

variable {α : Type u} {α' : Type v} {e : α → Tree} {e' : α' → Tree} {β γ ι κ : α → Type} [∀ a, Coded (β a)]
  [∀ a, Coded (γ a)] [∀ a, Coded (ι a)] [∀ a, Coded (κ a)]
variable {n m : α → ℕ}

/-! ## The sections of a list of lists -/

private theorem PTime.sections_of_notMem {L : ∀ a, List (List (β a))} (hL : PTime e L)
    (bd : PBound e fun a => ((L a).map List.length).prod) (ne : ∀ a, [] ∉ L a) : PTime e fun a => (L a).sections := by
  have size := hL.size
  have len := hL.length.pbound
  refine PTime.listRec (σ := fun _ => List.sections) (f := fun _ l acc => acc.flatMap fun s => l.map fun x => x :: s)
    (fun _ _ _ => rfl) hL (show PTime e fun _ => [[]] by ptime) (by ptime)
    (b := fun a => ((L a).map List.length).prod * ((L a).length * ((enc (L a)).size + 1) + 1 + 1) + 1)
    (by ptime [PBound.add, PBound.mul]) fun a S ⟨P, hP⟩ => ?_
  have count : S.sections.length ≤ ((L a).map List.length).prod := by
    rw [length_sections, ← hP, List.map_append, List.prod_append]
    refine Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (List.prod_ne_zero fun h => ne a ?_))
    obtain ⟨l, hl, zero⟩ := List.mem_map.1 h
    exact hP ▸ List.mem_append_left _ (List.length_eq_zero_iff.1 zero ▸ hl)
  refine (size_enc_list_le fun s hs => ?_).trans (Nat.succ_le_succ (Nat.mul_le_mul_right _ count))
  have short : s.length ≤ (L a).length := by simp [List.mem_sections_length hs, ← hP]
  refine (size_enc_list_le fun x hx => ?_).trans (Nat.succ_le_succ (Nat.mul_le_mul_right _ short))
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  have hk' : k < S.length := List.mem_sections_length hs ▸ hk
  exact (size_enc_le_of_mem ((List.mem_sections.1 hs).get hk hk')).trans
    (size_enc_le_of_mem (hP ▸ List.mem_append_right _ (List.get_mem _ _)))

/-- The list of all ways of picking one member from each list is computed, provided their number is
polynomially bounded. -/
@[ptime] theorem PTime.sections {L : ∀ a, List (List (β a))} (hL : PTime e L)
    (bd : PBound e fun a => ((L a).map List.length).prod) : PTime e fun a => (L a).sections := by
  classical
  refine (PTime.dite (c := fun a => [] ∈ L a) (f := fun _ _ => []) (g := fun a _ => (L a).sections) (by ptime)
    (by ptime) (sections_of_notMem (by ptime) (by ptime) Subtype.property)).congr fun a => ?_
  split_ifs with h
  · exact List.sections_eq_nil_of_isEmpty (List.any_eq_true.2 ⟨[], h, rfl⟩)
  · rfl

/-! ## Listed types -/
section Listed
variable [∀ a, Finite (ι a)] [∀ a, Finite (κ a)]

@[ptime] theorem PTime.natCard (h : Listed e ι) : PTime e fun a => Nat.card (ι a) :=
  (PTime.length h).congr fun _ => length_allOf.symm
theorem Listed.pbound_card (h : Listed e ι) : PBound e fun a => Nat.card (ι a) := (PTime.natCard h).pbound
@[ptime] theorem PTime.fintypeCard {ι : α → Type} [∀ a, Coded (ι a)] [∀ a, Fintype (ι a)] (h : Listed e ι) :
    PTime e fun a => Fintype.card (ι a) :=
  (PTime.natCard h).congr fun _ => Nat.card_eq_fintype_card.symm

theorem Listed.of_surjective {f : ∀ a, ι a → κ a} (h : Listed e ι) (hf : PTime (ext e ι) fun p => f p.1 p.2)
    (surj : ∀ a, Function.Surjective (f a)) : Listed e κ :=
  .of_list (PTime.map h hf) fun a k => by simpa using surj a k

/-- If `φ` preserves codes and its range is given by a computed list, then its domain is a listed type. -/
theorem Listed.of_range {φ : ∀ a, ι a → β a} {l : ∀ a, List (β a)} (same : ∀ a i, enc i = enc (φ a i))
    (hl : PTime e l) (h : ∀ a b, b ∈ l a ↔ ∃ i, φ a i = b) : Listed e ι := by
  have ex (a) : l a ∈ Set.range (List.map (φ a)) := Set.range_list_map (φ a) ▸ fun b hb => (h a b).1 hb
  choose l' hl' using ex
  refine .of_list (l := l') (PTree.congr hl fun a => ?_) fun a i => ?_
  · rw [← hl']
    exact congrArg Tree.ofList (by simp [same])
  · obtain ⟨j, hj, eq⟩ := List.mem_map.1 (hl' a ▸ (h a _).2 ⟨i, rfl⟩)
    rwa [← enc_injective (same a j ▸ same a i ▸ congrArg enc eq : enc j = enc i)]

@[ptime] theorem Listed.fin (hn : PTime e n) : Listed e fun a => Fin (n a) := .of_list hn.finRange (by simp)
theorem PTime.of_listed_fin (h : Listed e fun a => Fin (n a)) : PTime e n := (PTime.natCard h).congr (by simp)
@[ptime] theorem Listed.zmod [∀ a, NeZero (n a)] (hn : PTime e n) : Listed e fun a => ZMod (n a) :=
  .of_range (φ := fun _ => ZMod.val) (fun _ _ => rfl) hn.range fun _ k =>
    List.mem_range.trans ⟨fun h => ⟨k, ZMod.val_cast_of_lt h⟩, fun ⟨i, hi⟩ => hi ▸ i.val_lt⟩
@[ptime] theorem Listed.prod (h : Listed e ι) (h' : Listed e κ) : Listed e fun a => ι a × κ a :=
  .of_list (l := fun a => (allOf (ι a)).flatMap fun i => (allOf (κ a)).map fun k => (i, k)) (by ptime) (by simp)
@[ptime] theorem Listed.sum (h : Listed e ι) (h' : Listed e κ) : Listed e fun a => ι a ⊕ κ a :=
  .of_list (l := fun a => (allOf (ι a)).map .inl ++ (allOf (κ a)).map .inr) (by ptime) (by simp)
@[ptime] theorem Listed.option (h : Listed e ι) : Listed e fun a => Option (ι a) :=
  .of_list (l := fun a => none :: (allOf (ι a)).map some) (by ptime) fun _ o => by cases o <;> simp

theorem Listed.of_sum_left (h : Listed e fun a => ι a ⊕ κ a) : Listed e ι :=
  .of_list (l := fun a => (allOf (ι a ⊕ κ a)).filterMap (Sum.elim some fun _ => none)) (by ptime) (by simp)
theorem Listed.of_sum_right (h : Listed e fun a => ι a ⊕ κ a) : Listed e κ :=
  .of_list (l := fun a => (allOf (ι a ⊕ κ a)).filterMap (Sum.elim (fun _ => none) some)) (by ptime) (by simp)
theorem Listed.of_option (h : Listed e fun a => Option (ι a)) : Listed e ι :=
  .of_list (l := fun a => (allOf (Option (ι a))).filterMap fun o => o) (by ptime) (by simp)
@[ptime] theorem Listed.subtype {p : ∀ a, ι a → Prop} (h : Listed e ι) (hp : PDec (ext e ι) fun x => p x.1 x.2) :
    Listed e fun a => Subtype (p a) := by
  classical
  exact .of_range (φ := fun _ => Subtype.val) (l := fun a => (allOf (ι a)).filter fun i => decide (p a i))
    (fun _ _ => rfl) (by ptime) (by simp)
@[ptime] theorem Listed.coeFinset {s : ∀ a, Finset (β a)} (hs : PTime e s) : Listed e fun a => {b // b ∈ s a} :=
  .of_range (φ := fun _ => Subtype.val) (fun _ _ => rfl) hs.sorted (by simp)

variable {δ : ∀ a, ι a → Type} [∀ a i, Coded (δ a i)] [∀ a i, Finite (δ a i)]

@[ptime] theorem Listed.sigma (h : Listed e ι) (h' : Listed (ext e ι) fun p => δ p.1 p.2) :
    Listed e fun a => Σ i, δ a i :=
  .of_list (l := fun a => (allOf (ι a)).flatMap fun i => (allOf (δ a i)).map fun x => ⟨i, x⟩) (by ptime)
    fun _ p => by simpa using ⟨p.1, p.2, rfl⟩

/-- For a function type to be listed, a bound on its cardinality is assumed. -/
@[ptime] theorem Listed.pi (h : Listed e ι) (h' : Listed (ext e ι) fun p => δ p.1 p.2)
    (bd : PBound e fun a => Nat.card (∀ i, δ a i)) : Listed e fun a => ∀ i, δ a i := by
  -- the graphs of the functions are the sections of the list of fibres
  let L (a) : List (List (Σ i, δ a i)) := (allOf (ι a)).map fun i => (allOf (δ a i)).map fun x => ⟨i, x⟩
  have hL : PTime e L := by unfold L; ptime
  refine .of_range (φ := fun a f => (allOf (ι a)).map fun i => (⟨i, f i⟩ : Σ i, δ a i)) (fun _ _ => rfl)
    (hL.sections (bd.of_le fun a => ?_)) fun a s => ?_
  · have := Fintype.ofFinite (ι a)
    simp [L, Function.comp_def, allOf_eq (β := ι a), prod_map_sorted, Nat.card_pi]
  have keys : s ∈ (L a).sections ↔ s.map Sigma.fst = allOf (ι a) := by
    rw [List.mem_sections, List.forall₂_map_right_iff, ← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff]
    refine ⟨.imp fun p i hp => ?_, .imp ?_⟩
    · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hp
      rfl
    · rintro p _ rfl
      exact List.mem_map.2 ⟨p.2, mem_allOf _, rfl⟩
  refine keys.trans ⟨fun hs => ?_, ?_⟩
  · have ex (i) : ∃ x, (⟨i, x⟩ : Σ i, δ a i) ∈ s := by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (hs ▸ mem_allOf i)
      exact ⟨p.2, hp⟩
    choose f hf using ex
    refine ⟨f, ?_⟩
    rw [← hs, List.map_map]
    exact (List.map_congr_left fun p hp => List.inj_on_of_nodup_map (hs ▸ nodup_allOf) (hf p.1) hp rfl).trans s.map_id
  · rintro ⟨f, rfl⟩
    simp [Function.comp_def]

/-- Functions whose domain has at most `k` points, for a constant `k`. -/
theorem Listed.fun_of_card_le (h : Listed e ι) (h' : Listed e κ) {k : ℕ} (le : ∀ a, Nat.card (ι a) ≤ k) :
    Listed e fun a => ι a → κ a := by
  refine .pi h (h'.pull _ ptree_ext) (((h'.pbound_card.add (.const 1)).pow k).of_le fun a => ?_)
  rw [Nat.card_fun]
  exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (le a))

variable {I : Type} [Coded I] [Finite I]

/-- Tuples of a fixed length with entries in a listed type. -/
theorem Listed.piConst (I : Type) [Coded I] [Finite I] (h : Listed e ι) : Listed e fun a => I → ι a :=
  .fun_of_card_le (.const I) h fun _ => le_rfl

/-- Tables with logarithmically many entries, taken from a fixed alphabet. -/
theorem Listed.tables {ι : α → Type} [∀ a, Coded (ι a)] [∀ a, Fintype (ι a)] (h : Listed e ι)
    (bd : PBound e fun a => 2 ^ Fintype.card (ι a)) : Listed e fun a => ι a → I :=
  .pi h (.const I) ((bd.pow (Nat.card I)).of_le fun a => by
    rw [Nat.card_fun, Nat.card_eq_fintype_card (α := ι a), pow_right_comm]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)

/-- Words over a fixed alphabet whose length is logarithmic. -/
theorem Listed.words {l : α → ℕ} (hl : PTime e l) (bd : PBound e fun a => 2 ^ l a) : Listed e fun a => Fin (l a) → I :=
  .tables (.fin hl) (by simpa using bd)

/-- The disjoint union of a fixed number of listed types is listed. -/
theorem Listed.sigma_const {δ : α → I → Type} [∀ a i, Coded (δ a i)] [∀ a i, Finite (δ a i)]
    (h : ∀ i, Listed e fun a => δ a i) : Listed e fun a => Σ i, δ a i :=
  .sigma (.const I) (PTime.unlam (.pi_const h))
end Listed

/-! ## Bounded types -/
section Bounded

@[ptime] theorem Bounded.prod (h : Bounded e β) (h' : Bounded e γ) : Bounded e fun a => β a × γ a :=
  let ⟨_, hb, le⟩ := h
  let ⟨_, hb', le'⟩ := h'
  ⟨_, (hb.add hb').add (.const 1), fun a x => Nat.succ_le_succ (Nat.add_le_add (le a x.1) (le' a x.2))⟩
@[ptime] theorem Bounded.sum (h : Bounded e β) (h' : Bounded e γ) : Bounded e fun a => β a ⊕ γ a := by
  obtain ⟨b, hb, le⟩ := h
  obtain ⟨b', hb', le'⟩ := h'
  refine ⟨_, (hb.add hb').add (.const 4), ?_⟩
  rintro a (x | x)
  · have := le a x
    change 1 + (enc x).size + 1 ≤ _
    omega
  · have := le' a x
    change 3 + (enc x).size + 1 ≤ _
    omega
@[ptime] theorem Bounded.option (h : Bounded e β) : Bounded e fun a => Option (β a) := by
  obtain ⟨b, hb, le⟩ := h
  refine ⟨_, hb.add (.const 2), ?_⟩
  rintro a (_ | x)
  · exact Nat.le_add_left 1 (b a + 1)
  · exact Nat.add_le_add_right (le a x) 2
@[ptime] theorem Bounded.subtype {p : ∀ a, β a → Prop} (h : Bounded e β) : Bounded e fun a => Subtype (p a) :=
  let ⟨b, hb, le⟩ := h
  ⟨b, hb, fun a x => le a x.1⟩
/-- A type is bounded if each of its codes is also a code of some given bounded type. -/
theorem Bounded.of_codes (h : Bounded e β) (φ : ∀ a, γ a → β a) (same : ∀ a x, enc x = enc (φ a x)) : Bounded e γ :=
  let ⟨b, hb, le⟩ := h
  ⟨b, hb, fun a x => same a x ▸ le a _⟩
/-- A computed map on a bounded type has small values, so its codomain is bounded if the map is onto. -/
theorem Bounded.of_surjective {f : ∀ a, β a → γ a} (h : Bounded e β) (hf : PTime (ext e β) fun p => f p.1 p.2)
    (surj : ∀ a, Function.Surjective (f a)) : Bounded e γ :=
  let ⟨b, hb, le⟩ := hf.size.exists_forall_le h
  ⟨b, hb, fun a => (surj a).forall.2 fun x => le ⟨a, x⟩⟩

variable [∀ a, Finite (ι a)] {δ : ∀ a, ι a → Type} [∀ a i, Coded (δ a i)]

@[ptime] theorem Bounded.finset (h : Listed e ι) : Bounded e fun a => Finset (ι a) :=
  (h.bounded.list h.pbound_card).of_codes
    (fun a s => ⟨sorted s, by simpa using Nat.card_le_card_of_injective _ (Subtype.val_injective (p := (· ∈ s)))⟩)
    fun _ _ => rfl
@[ptime] theorem Bounded.sigma (h : Listed e ι) (h' : Bounded (ext e ι) fun p => δ p.1 p.2) :
    Bounded e fun a => Σ i, δ a i := by
  obtain ⟨b, hb, le⟩ := h.bounded
  obtain ⟨c, hc, le'⟩ := h'
  obtain ⟨c', hc', le''⟩ := hc.exists_forall_le h.bounded
  exact ⟨_, (hb.add hc').add (.const 1), fun a x =>
    Nat.succ_le_succ (Nat.add_le_add (le a x.1) ((le' ⟨a, x.1⟩ x.2).trans (le'' ⟨a, x.1⟩)))⟩
@[ptime] theorem Bounded.pi (h : Listed e ι) (h' : Bounded (ext e ι) fun p => δ p.1 p.2) :
    Bounded e fun a => ∀ i, δ a i :=
  ((Bounded.sigma h h').list h.pbound_card).of_codes (fun a f => ⟨(allOf (ι a)).map fun i => ⟨i, f i⟩, by simp⟩)
    fun _ _ => rfl
/-- A table over a listed type is small if its values are small. -/
theorem PSize.pi {f : ∀ a, ι a → β a} (h : Listed e ι)
    (hf : PSize (fun p : Σ a, ι a => e p.1) fun p => f p.1 p.2) : PSize e f := by
  refine PSize.list (l := fun a => (allOf (ι a)).map fun i => (⟨i, f a i⟩ : Σ _, β a))
    (h.pbound_card.of_le fun a => by simp) ?_
  have key (p : Σ a, {x // x ∈ (allOf (ι a)).map fun i => (⟨i, f a i⟩ : Σ _, β a)}) : p.2.1.2 = f p.1 p.2.1.1 := by
    obtain ⟨i, -, hi⟩ := List.mem_map.1 p.2.2
    rw [← hi]
  refine PSize.pair (f := fun p : Σ a, {x // x ∈ (allOf (ι a)).map fun i => (⟨i, f a i⟩ : Σ _, β a)} => p.2.1.1)
    ((h.bounded.pull _ .self).psize _) ?_
  exact (hf.pull (fun p => ⟨p.1, p.2.1.1⟩) .self).of_le fun p => (congrArg (fun y => (enc y).size) (key p)).le
end Bounded

/-! ## Functions on finite types -/
section Pi
variable [∀ a, Finite (ι a)] [∀ a, Finite (κ a)] {δ : ∀ a, ι a → Type} [∀ a i, Coded (δ a i)]

@[ptime] theorem PTime.update [∀ a, DecidableEq (ι a)] {f : ∀ a i, δ a i} {i : ∀ a, ι a} {x : ∀ a, δ a (i a)}
    (hf : PTime e f) (hi : PTime e i) (hx : PTime e x) : PTime e fun a => Function.update (f a) (i a) (x a) := by
  have row : PTime (ext e ι) fun p => if p.2 = i p.1 then (⟨i p.1, x p.1⟩ : Σ j, δ p.1 j) else ⟨p.2, f p.1 p.2⟩ := by
    ptime
  have row' : PTime (ext e ι) fun p => (⟨p.2, Function.update (f p.1) (i p.1) (x p.1) p.2⟩ : Σ j, δ p.1 j) := by
    refine row.congr fun ⟨a, j⟩ => ?_
    split_ifs with h
    · obtain rfl : j = i a := h
      simp
    · rw [Function.update_of_ne h]
  exact .lam hf.listed row'.sigmaSnd
@[ptime] theorem PTime.sumElimTable {f : ∀ a, ι a → β a} {g : ∀ a, κ a → β a} (hf : PTime e f) (hg : PTime e g) :
    PTime e fun a => Sum.elim (f a) (g a) :=
  .lam (hf.listed.sum hg.listed) (by ptime)
@[ptime] theorem PTime.finProdFinEquiv {x : ∀ a, Fin (m a) × Fin (n a)} (hn : PTime e n) (hx : PTime e x) :
    PTime e fun a => finProdFinEquiv (x a) :=
  show PTime e fun a => (x a).2.val + n a * (x a).1.val by ptime
@[ptime] theorem PTime.finProdFinEquiv_symm {x : ∀ a, Fin (m a * n a)} (hn : PTime e n) (hx : PTime e x) :
    PTime e fun a => _root_.finProdFinEquiv.symm (x a) :=
  show PTime e fun a => ((x a).val / n a, (x a).val % n a) by ptime
@[ptime] theorem PTime.finSumFinEquiv {x : ∀ a, Fin (m a) ⊕ Fin (n a)} (hm : PTime e m) (hx : PTime e x) :
    PTime e fun a => finSumFinEquiv (x a) :=
  show PTime e fun a => Sum.elim (fun i => Fin.castAdd (n a) i) (fun j => Fin.natAdd (m a) j) (x a) by ptime
@[ptime] theorem PTime.finSumFinEquiv_symm {x : ∀ a, Fin (m a + n a)} (hm : PTime e m) (hx : PTime e x) :
    PTime e fun a => _root_.finSumFinEquiv.symm (x a) := by
  have : PTime e fun a => if h : (x a).val < m a then (.inl ⟨x a, h⟩ : Fin (m a) ⊕ Fin (n a))
      else .inr ⟨x a - m a, by omega⟩ := by ptime
  refine this.congr fun a => ?_
  rw [Equiv.symm_apply_eq]
  split_ifs with h <;> ext <;> simp
  omega
@[ptime] theorem PTime.finAppend {f : ∀ a, Fin (m a) → β a} {g : ∀ a, Fin (n a) → β a} (hf : PTime e f)
    (hg : PTime e g) : PTime e fun a => Fin.append (f a) (g a) := by
  have hm := of_listed_fin hf.listed
  have hn := of_listed_fin hg.listed
  have : PTime e fun a j => Sum.elim (f a) (g a) (_root_.finSumFinEquiv.symm j) := by ptime
  refine this.congr fun a => funext fun j => ?_
  induction j using Fin.addCases <;> simp
@[ptime] theorem PTime.finCons {x : ∀ a, β a} {f : ∀ a, Fin (n a) → β a} (hx : PTime e x) (hf : PTime e f) :
    PTime e fun a => (Fin.cons (x a) (f a) : Fin (n a + 1) → β a) := by
  have hn := of_listed_fin hf.listed
  have : PTime e fun a (j : Fin (n a + 1)) => if h : j.val = 0 then x a else f a ⟨j - 1, by omega⟩ := by ptime
  refine this.congr fun a => funext fun j => ?_
  induction j using Fin.cases <;> simp
@[ptime] theorem PTime.finSnoc {x : ∀ a, β a} {f : ∀ a, Fin (n a) → β a} (hf : PTime e f) (hx : PTime e x) :
    PTime e fun a => (Fin.snoc (f a) (x a) : Fin (n a + 1) → β a) := by
  have hn := of_listed_fin hf.listed
  have : PTime e fun a (j : Fin (n a + 1)) => if h : j.val < n a then f a ⟨j, h⟩ else x a := by ptime
  refine this.congr fun a => funext fun j => ?_
  induction j using Fin.lastCases <;> simp
@[ptime] theorem PTime.orZero [∀ a, Zero (β a)] {f : ∀ a, Fin (n a) → β a} (zero : PTime e fun a => (0 : β a))
    (hf : PTime e f) (hm : PTime e m) : PTime e fun a => orZero (f a) (m a) := by
  have := of_listed_fin hf.listed
  unfold Complexity.orZero
  ptime
@[ptime] theorem PTime.finTail {f : ∀ a, Fin (n a + 1) → β a} (hf : PTime e f) : PTime e fun a => Fin.tail (f a) := by
  have hn : PTime e n := (of_listed_fin hf.listed).subNat (.const 1)
  show PTime e fun a (j : Fin (n a)) => f a j.succ
  ptime
@[ptime] theorem PTime.vecEmpty : PTime e fun a => (![] : Fin 0 → β a) := .lam (.const _) .elim0
@[ptime] theorem PTime.vecCons {x : ∀ a, β a} {f : ∀ a, Fin (n a) → β a} (hx : PTime e x) (hf : PTime e f) :
    PTime e fun a => Matrix.vecCons (x a) (f a) := hx.finCons hf
end Pi

end Complexity
