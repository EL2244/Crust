import Mathlib
import Foundations.Math.CardEx
import Foundations.PolyTime.Calculus.Finset

/-! Defines predicates whose satisfying elements are listed in polynomial time. Proves closure properties,
polynomial cardinality bounds, membership decision, listing of subsets of small sets, and existence of
polynomial-time maps injective on the listed elements. -/

noncomputable section

namespace Pke.Unif

universe u v

variable {α : Type u} {α' : Type v} {e : α → Tree} {e' : α' → Tree} {β γ : α → Type} [∀ a, Coded (β a)]
  [∀ a, Coded (γ a)]

/-- A list of exactly the elements satisfying `P a` is computed in polynomial time. -/
def UFew (e : α → Tree) (P : ∀ a, β a → Prop) : Prop :=
  ∃ l : ∀ a, List (β a), PTime e l ∧ ∀ a y, y ∈ l a ↔ P a y

namespace UFew

variable {P Q : ∀ a, β a → Prop} {R : ∀ a, β a → γ a → Prop} {n : α → ℕ}

theorem pull (h : UFew e P) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : UFew e' fun a => P (φ a) :=
  let ⟨_, hl, mem⟩ := h
  ⟨_, hl.pull φ hφ, fun a => mem (φ a)⟩
theorem weaken {ι : α → Type} [∀ a, Coded (ι a)] (h : UFew e P) : UFew (ext e ι) fun p => P p.1 := h.pull _ ptree_ext
theorem restrict {c : α → Prop} (h : UFew e P) : UFew (sub e c) fun p => P p.1 := h.pull _ ptree_sub
theorem congr (h : UFew e P) (eq : ∀ a y, Q a y ↔ P a y) : UFew e Q :=
  let ⟨l, hl, mem⟩ := h
  ⟨l, hl, fun a y => (mem a y).trans (eq a y).symm⟩
theorem finite (h : UFew e P) (a : α) : Finite {y // P a y} :=
  let ⟨l, _, mem⟩ := h
  ((l a).finite_toSet.subset fun y hy => (mem a y).2 hy).to_subtype
theorem listed [∀ a, Finite {y // P a y}] (h : UFew e P) : Listed e fun a => {y // P a y} :=
  let ⟨_, hl, mem⟩ := h
  .of_range (φ := fun _ => Subtype.val) (fun _ _ => rfl) hl (by simp [mem])
theorem of_listed [∀ a, Finite {y // P a y}] (h : Listed e fun a => {y // P a y}) : UFew e P :=
  ⟨_, PTime.map (f := fun _ => Subtype.val) h PTime.var.subtypeVal, by simp⟩
theorem pbound_card (h : UFew e P) : PBound e fun a => Nat.card {y // P a y} :=
  have := h.finite
  h.listed.pbound_card
/-- If the members of a finite set are listed, the set is computed. -/
theorem ptime_finset {s : ∀ a, Finset (β a)} (h : UFew e P) (eq : ∀ a y, y ∈ s a ↔ P a y) : PTime e s :=
  let ⟨l, hl, mem⟩ := h
  .finset_of_list l hl fun a y => (eq a y).trans (mem a y).symm
theorem exists_finset (h : UFew e P) : ∃ s : ∀ a, Finset (β a), PTime e s ∧ ∀ a y, y ∈ s a ↔ P a y := by
  classical
  obtain ⟨l, hl, mem⟩ := h
  exact ⟨_, hl.toFinset, by simpa using mem⟩

/-! ## Deciding properties -/

theorem dec {y : ∀ a, β a} (h : UFew e P) (hy : PTime e y) : PDec e fun a => P a (y a) :=
  let ⟨_, hl, mem⟩ := h
  (PDec.memList hy hl).congr fun a => (mem a _).symm
theorem bex (h : UFew e P) (hQ : PDec (ext e β) fun p => Q p.1 p.2) : PDec e fun a => ∃ y, P a y ∧ Q a y :=
  let ⟨_, hl, mem⟩ := h
  (PDec.bexList hl hQ).congr (by simp [mem])
theorem ball (h : UFew e P) (hQ : PDec (ext e β) fun p => Q p.1 p.2) : PDec e fun a => ∀ y, P a y → Q a y :=
  let ⟨_, hl, mem⟩ := h
  (PDec.ballList hl hQ).congr (by simp [mem])
/-- Exhaustive search: if an instance always exists, one is computed. -/
theorem exists_ptime (h : UFew e P) (ex : ∀ a, ∃ y, P a y) : ∃ y : ∀ a, β a, PTime e y ∧ ∀ a, P a (y a) := by
  have := h.finite
  obtain ⟨y, hy, -⟩ := PDec.exists_ptime (p := fun _ _ => True) h.listed (.const _) fun a =>
    ⟨⟨_, (ex a).choose_spec⟩, trivial⟩
  exact ⟨fun a => (y a).1, hy, fun a => (y a).2⟩
/-- The value at some listed element, when such an element exists, given that all listed elements yield the
same value. -/
theorem dite_choose {g : ∀ a, β a → γ a} {d : ∀ a, γ a} [∀ a, Decidable (∃ x, P a x)] (h : UFew e P)
    (unique : ∀ a x y, P a x → P a y → g a x = g a y)
    (hg : PTime (sub (ext e β) fun p => P p.1 p.2) fun p => g p.1.1 p.1.2) (hd : PTime e d) :
    PTime e fun a => if h : ∃ x, P a x then g a h.choose else d a := by
  refine .dite ((h.bex (Q := fun _ _ => True) (.const _)).congr (by simp)) ?_ hd.restrict
  obtain ⟨y, hy, good⟩ := (h.restrict (c := fun a => ∃ x, P a x)).exists_ptime fun p => p.2
  exact (hg.pull (fun p : {a // ∃ x, P a x} => ⟨⟨p.1, y p⟩, good p⟩) hy.ptree_ext).congr fun p =>
    unique _ _ _ p.2.choose_spec (good p)

/-! ## Rules for building listings -/

theorem memList {l : ∀ a, List (β a)} (hl : PTime e l) : UFew e fun a y => y ∈ l a := ⟨l, hl, fun _ _ => .rfl⟩
theorem mem {s : ∀ a, Finset (β a)} (hs : PTime e s) : UFew e fun a y => y ∈ s a :=
  ⟨_, hs.sorted, fun _ _ => mem_sorted⟩
theorem eq {x : ∀ a, β a} (hx : PTime e x) : UFew e fun a y => y = x a := ⟨_, hx.cons .nil, by simp⟩
theorem lt (hn : PTime e n) : UFew e fun a j => j < n a := ⟨_, hn.range, by simp⟩
theorem le (hn : PTime e n) : UFew e fun a j => j ≤ n a :=
  (lt hn.succ).congr fun _ _ => Nat.lt_succ_iff.symm
theorem empty : UFew e fun a (_ : β a) => False := ⟨_, .nil, by simp⟩
theorem univ [∀ a, Finite (β a)] (h : Listed e β) : UFew e fun a (_ : β a) => True := ⟨_, h, by simp⟩
/-- On a listed type, the instances of a decided property are listed. -/
theorem of_pdec [∀ a, Finite (β a)] (h : Listed e β) (hP : PDec (ext e β) fun p => P p.1 p.2) : UFew e P :=
  .of_listed (h.subtype hP)
/-- A property independent of the parameters that has finitely many instances. -/
theorem const {β : Type} [Coded β] (P : β → Prop) [Finite {y // P y}] : UFew e fun _ => P :=
  .of_listed (.const _)
theorem or (h : UFew e P) (h' : UFew e Q) : UFew e fun a y => P a y ∨ Q a y :=
  let ⟨_, hl, mem⟩ := h
  let ⟨_, hl', mem'⟩ := h'
  ⟨_, hl.append hl', by simp [mem, mem']⟩
theorem filter (h : UFew e P) (hQ : PDec (ext e β) fun p => Q p.1 p.2) : UFew e fun a y => P a y ∧ Q a y := by
  classical
  obtain ⟨l, hl, mem⟩ := h
  exact ⟨_, hl.filter (p := fun a y => decide (Q a y)) (.decide hQ), by simp [mem]⟩
/-- Conjunction with a decided condition on the parameters. -/
theorem cond {c : α → Prop} (hc : PDec e c) (h : UFew (sub e c) fun p => P p.1) : UFew e fun a y => c a ∧ P a y := by
  classical
  obtain ⟨l, hl, mem⟩ := h
  refine ⟨fun a => if h : c a then l ⟨a, h⟩ else [], .dite hc hl .nil, fun a y => ?_⟩
  by_cases h : c a <;> simp [h, mem]
theorem of_imp (h : UFew e Q) (hP : PDec (ext e β) fun p => P p.1 p.2) (imp : ∀ a y, P a y → Q a y) : UFew e P :=
  (h.filter hP).congr fun a y => ⟨fun hy => ⟨imp a y hy, hy⟩, And.right⟩
theorem ex' (h : UFew e P) (h' : UFew (sub (ext e β) fun p => P p.1 p.2) fun p y => R p.1.1 p.1.2 y) :
    UFew e fun a y => ∃ x, P a x ∧ R a x y := by
  obtain ⟨l, hl, mem⟩ := h
  obtain ⟨m, hm, mem'⟩ := h'
  refine ⟨_, PTime.flatMap (f := fun a (x : {x // x ∈ l a}) => m ⟨⟨a, x.1⟩, (mem _ _).1 x.2⟩) hl.attach
    (hm.pull (fun p : Σ a, {x // x ∈ l a} => ⟨⟨p.1, p.2.1⟩, (mem _ _).1 p.2.2⟩) .self), fun a y => ?_⟩
  simp [mem, mem']
theorem ex (h : UFew e P) (h' : UFew (ext e β) fun p y => R p.1 p.2 y) : UFew e fun a y => ∃ x, P a x ∧ R a x y :=
  h.ex' h'.restrict
theorem any [∀ a, Finite (β a)] (h : Listed e β) (h' : UFew (ext e β) fun p y => R p.1 p.2 y) :
    UFew e fun a y => ∃ x, R a x y :=
  ((univ h).ex h').congr (by simp)
/-- A union indexed by a fixed finite type. -/
theorem anyConst {I : Type} [Finite I] {R : ∀ a, I → γ a → Prop} (h : ∀ i, UFew e fun a y => R a i y) :
    UFew e fun a y => ∃ i, R a i y := by
  let := Coded.ofFinite I
  choose l hl mem using h
  exact ⟨_, PTime.flatMap_const (l := allOf I) fun i _ => hl i, by simp [mem]⟩
theorem image {f : ∀ a, β a → γ a} (h : UFew e P) (hf : PTime (ext e β) fun p => f p.1 p.2) :
    UFew e fun a y => ∃ x, P a x ∧ y = f a x := h.ex (eq hf)
/-- A decided property, every instance of which is the image of a listed element under a computed map. -/
theorem of_range {S : ∀ a, γ a → Prop} {f : ∀ a, β a → γ a} (h : UFew e P) (hf : PTime (ext e β) fun p => f p.1 p.2)
    (hS : PDec (ext e γ) fun p => S p.1 p.2) (onto : ∀ a y, S a y → ∃ x, P a x ∧ y = f a x) : UFew e S :=
  (h.image hf).of_imp hS onto
theorem prod {S : ∀ a, γ a → Prop} (h : UFew e P) (h' : UFew e S) :
    UFew e fun a (y : β a × γ a) => P a y.1 ∧ S a y.2 :=
  (h.ex (R := fun a x (y : β a × γ a) => ∃ z, S a z ∧ y = (x, z)) (h'.weaken.image (by ptime))).congr fun _ y =>
    ⟨fun hy => ⟨y.1, hy.1, y.2, hy.2, rfl⟩, by rintro ⟨x, hx, z, hz, rfl⟩; exact ⟨hx, hz⟩⟩
theorem sum {S : ∀ a, γ a → Prop} (h : UFew e P) (h' : UFew e S) : UFew e fun a => Sum.elim (P a) (S a) :=
  ((h.image (f := fun _ => Sum.inl) (by ptime)).or (h'.image (f := fun _ => Sum.inr) (by ptime))).congr fun _ y => by
    cases y <;> simp
theorem option (h : UFew e P) : UFew e fun a (o : Option (β a)) => ∀ y ∈ o, P a y :=
  ((eq .none).or (h.image (f := fun _ => some) (by ptime))).congr fun _ o => by cases o <;> simp
/-- Tuples indexed by a fixed finite type. -/
theorem piConst {I : Type} [Coded I] [Finite I] {R : ∀ a, I → β a → Prop} (h : ∀ i, UFew e fun a y => R a i y) :
    UFew e fun a (f : I → β a) => ∀ i, R a i (f i) := by
  have := fun i => (h i).finite
  have all : Listed e fun a => ∀ i, {y // R a i y} := by
    refine .pi (.const I) (PTime.unlam (.pi_const fun i => (h i).listed)) ?_
    have := (anyConst h).finite
    exact (Listed.piConst I (anyConst h).listed).pbound_card.of_le fun a => Nat.card_le_card_of_injective
      (fun f i => ⟨(f i).1, i, (f i).2⟩) fun f g eq => funext fun i => Subtype.ext (congrArg (fun f => (f i).1) eq)
  refine (any (R := fun a f g => g = fun i => (f i).1) all (eq (by ptime))).congr fun a g =>
    ⟨fun hg => ⟨fun i => ⟨g i, hg i⟩, rfl⟩, ?_⟩
  rintro ⟨f, rfl⟩ i
  exact (f i).2
/-- Lists of bounded length: the lists of length at most `n a` whose entries satisfy `P` are few (`UFew`),
if the elements satisfying `P` are few, `n` is computed, and (their number + 1) ^ `n a` is
polynomially bounded. -/
theorem lists (h : UFew e P) (hn : PTime e n) (bd : PBound e fun a => (Nat.card {y // P a y} + 1) ^ n a) :
    UFew e fun a (l : List (β a)) => l.length ≤ n a ∧ ∀ y ∈ l, P a y := by
  have := h.finite
  have all := h.listed
  have tuples : Listed (sub (ext e fun _ => ℕ) fun p => p.2 ≤ n p.1) fun p => Fin p.1.2 → {y // P p.1.1 y} := by
    refine .pi (by ptime) (by ptime) ((bd.pull (fun p => p.1.1) (ptree_ext.pull _ ptree_sub)).of_le fun p => ?_)
    rw [Nat.card_fun, Nat.card_fin]
    exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) p.2)
  refine ((le hn).ex' (R := fun a k l => ∃ f : Fin k → {y // P a y}, l = List.ofFn fun i => (f i).1)
    (any tuples (eq (by ptime)))).congr fun a l => ⟨fun hl => ?_, ?_⟩
  · exact ⟨_, hl.1, fun i => ⟨l[i], hl.2 _ (List.getElem_mem _)⟩, by simp⟩
  · rintro ⟨k, hk, f, rfl⟩
    exact ⟨by simpa, List.forall_mem_ofFn_iff.2 fun i => (f i).2⟩
theorem lists_const (h : UFew e P) (k : ℕ) : UFew e fun a (l : List (β a)) => l.length ≤ k ∧ ∀ y ∈ l, P a y :=
  h.lists (.const k) ((h.pbound_card.add (.const 1)).pow k)
/-- Finite sets of instances, of bounded cardinality. -/
theorem finsets (h : UFew e P) (hn : PTime e n) (bd : PBound e fun a => (Nat.card {y // P a y} + 1) ^ n a) :
    UFew e fun a (s : Finset (β a)) => s.card ≤ n a ∧ ∀ y ∈ s, P a y := by
  classical
  refine ((h.lists hn bd).image (f := fun _ => List.toFinset) (by ptime)).congr fun a s =>
    ⟨fun hs => ⟨sorted s, by simpa using hs, by simp⟩, ?_⟩
  rintro ⟨l, hl, rfl⟩
  exact ⟨l.toFinset_card_le.trans hl.1, by simpa using hl.2⟩
theorem finsets_const (h : UFew e P) (k : ℕ) : UFew e fun a (s : Finset (β a)) => s.card ≤ k ∧ ∀ y ∈ s, P a y :=
  h.finsets (.const k) ((h.pbound_card.add (.const 1)).pow k)
/-- The subsets of a computed set `t a` are listed, provided `2 ^ (t a).card` is polynomially bounded. -/
theorem subsets {t : ∀ a, Finset (β a)} (ht : PTime e t) (bd : PBound e fun a => 2 ^ (t a).card) :
    UFew e fun a s => s ⊆ t a := (mem (ht.powerset bd)).congr (by simp)
theorem subsets_const {t : ∀ a, Finset (β a)} (ht : PTime e t) {k : ℕ} (le : ∀ a, (t a).card ≤ k) :
    UFew e fun a s => s ⊆ t a :=
  subsets ht ((PBound.const (2 ^ k)).of_le fun a => Nat.pow_le_pow_right Nat.two_pos (le a))

attribute [ptime] or eq lt le mem memList empty cond ex any filter prod

/-! ## Facts about names -/

/-- A computed map that assigns distinct numbers, below their count, to the listed elements, and zero to all
other elements. -/
theorem exists_index (h : UFew e P) : ∃ f : ∀ a, β a → ℕ, PTime (ext e β) (fun p => f p.1 p.2) ∧
    ∀ a, Set.InjOn (f a) {x | P a x} ∧ (∀ x, P a x → f a x < Nat.card {x // P a x}) ∧ ∀ x, ¬P a x → f a x = 0 := by
  classical
  obtain ⟨s, hs, mem⟩ := h.exists_finset
  refine ⟨fun a x => if x ∈ s a then (sorted (s a)).idxOf x else 0, by ptime, fun a =>
    ⟨fun x hx y hy eq => ?_, fun x hx => ?_, fun x hx => ite_eq_right (mt (mem a x).1 hx)⟩⟩
  · have hx := (mem a x).2 hx
    simp only [hx, (mem a y).2 hy, ite_true] at eq
    exact (List.idxOf_inj (mem_sorted.2 hx)).1 eq
  · have hx := (mem a x).2 hx
    simp only [hx, ite_true, Nat.subtype_card (s a) (mem a), ← length_sorted]
    exact List.idxOf_lt_length_of_mem (mem_sorted.2 hx)
/-- A computed map that sends the listed elements satisfying `P` injectively to listed elements satisfying `S`,
when the latter exist and are at least as many. -/
theorem exists_injOn_mapsTo {S : ∀ a, γ a → Prop} (h : UFew e P) (h' : UFew e S) (ne : ∀ a, ∃ y, S a y)
    (le : ∀ a, Nat.card {x // P a x} ≤ Nat.card {y // S a y}) :
    ∃ f : ∀ a, β a → γ a, PTime (ext e β) (fun p => f p.1 p.2) ∧
      ∀ a, Set.InjOn (f a) {x | P a x} ∧ ∀ x, S a (f a x) := by
  obtain ⟨f, hf, good⟩ := h.exists_index
  obtain ⟨t, ht, mem⟩ := h'.exists_finset
  obtain ⟨y, hy, good'⟩ := h'.exists_ptime ne
  have lt (a x) (hx : P a x) : f a x < (sorted (t a)).length := by
    rw [length_sorted, ← Nat.subtype_card (t a) (mem a)]
    exact ((good a).2.1 x hx).trans_le (le a)
  refine ⟨fun a x => (sorted (t a)).getD (f a x) (y a), by ptime, fun a => ⟨fun x hx x' hx' eq => ?_, fun x => ?_⟩⟩
  · simp only [List.getD_eq_getElem _ _ (lt a x hx), List.getD_eq_getElem _ _ (lt a x' hx')] at eq
    exact (good a).1 hx hx' ((nodup_sorted _).getElem_inj_iff.1 eq)
  · dsimp only
    rcases lt_or_ge (f a x) (sorted (t a)).length with h | h
    · rw [List.getD_eq_getElem _ _ h]
      exact (mem a _).1 (mem_sorted.1 (List.getElem_mem _))
    · rw [List.getD_eq_default _ _ h]
      exact good' a
variable {U k : α → ℕ}
theorem exists_injOn [∀ a, Finite (γ a)] (h : UFew e P) (hγ : Listed e γ) (c : ∀ a, CardLe (U a) {x // P a x} (k a))
    (le : ∀ a, U a ^ k a ≤ Nat.card (γ a)) :
    ∃ f : ∀ a, β a → γ a, PTime (ext e β) (fun p => f p.1 p.2) ∧ ∀ a, Set.InjOn (f a) {x | P a x} := by
  have pos (a) : 0 < Nat.card (γ a) := (Nat.pow_pos (by have := (c a).two_le; omega)).trans_le (le a)
  obtain ⟨f, hf, good⟩ := h.exists_injOn_mapsTo (univ hγ) (fun a => ⟨(Nat.card_pos_iff.1 (pos a)).1.some, trivial⟩)
    fun a => (c a).le.trans ((le a).trans (by simp))
  exact ⟨f, hf, fun a => (good a).1⟩
theorem exists_injOn_lt (h : UFew e P) (c : ∀ a, CardLe (U a) {x // P a x} (k a)) (le : ∀ a, U a ^ k a ≤ n a) :
    ∃ f : ∀ a, β a → ℕ, PTime (ext e β) (fun p => f p.1 p.2) ∧ ∀ a, Set.InjOn (f a) {x | P a x} ∧ ∀ x, f a x < n a := by
  obtain ⟨f, hf, good⟩ := h.exists_index
  refine ⟨f, hf, fun a => ⟨(good a).1, fun x => ?_⟩⟩
  by_cases hx : P a x
  · exact ((good a).2.1 x hx).trans_le ((c a).le.trans (le a))
  · exact (good a).2.2 x hx ▸ (Nat.pow_pos (by have := (c a).two_le; omega)).trans_le (le a)

end UFew

end Pke.Unif
