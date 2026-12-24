import Vrf.Transparency.Statement.Histories
/-! # What the absence of breaks gives, and Lemma 3 -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Vrf.Transparency.Anchored
open Classical Common Vrf.Nizk Vrf.Core Alternating
variable {X Key S F Sh C Sd A : Type} [Field F] [AddCommGroup Sh] {c : Cipher Key F Sh} {H : Hash X S F C Sd} {n : ℕ}

section Parts
variable (c H) (k : Key) (p : Pk S F) (a : F × Entry F C)
def rk : Key := c.r k (H.points p a.1 0)
def Sealed : Prop := c.E (rk c H k p a) (H.points p a.1 1) = a.2.t
def uOf : F := a.2.c + c.E (rk c H k p a) (H.points p a.1 2)
def dOf : F := a.2.e + c.E (rk c H k p a) (H.points p a.1 3)
def ptr : F := c.E (rk c H k p a) (H.points p a.1 4)
def lab (u : F) : F := c.E k ((H.mask p).1 * u + (H.mask p).2)
theorem gives_eq : gives c H k (p, a) =
    (ptr c H k p a, uOf c H k p a, if a.2.kind = .carried then dOf c H k p a else H.digest (p, a)) := by
  by_cases h : a.2.kind = .carried <;> simp [gives, Cipher.given, ptr, uOf, dOf, rk, h]
theorem takes_eq (y : F) : takes c H k y (p, a) = (y, uOf c H k p a, dOf c H k p a) := rfl
/-- A key that was extracted and opens the public key. -/
def Has (ks : List Key) (p : Pk S F) (k : Key) : Prop := k ∈ ks ∧ c.opens (H.pub p) k
def Built (a : Placed S F C × Key) : Prop := c.E a.2 (H.points a.1.1 a.1.2.1 1) = a.1.2.2.t
end Parts

variable (c H) in
structure Safe (ks : List Key) (g : Fin (n + 1) → Gen S F Sh C A) (seen : List (Placed S F C × Key)) : Prop where
  key : ∀ j k k', Has c H ks (g j).pk k → Has c H ks (g j).pk k' → k = k'
  both : ∀ a ∈ seen, ∀ b ∈ seen, a.1 = b.1 → a.2 = b.2
  ours : ∀ a ∈ seen, ∀ k ∈ ks, Sealed c H k a.1.1 a.1.2 → a.2 = rk c H k a.1.1 a.1.2
  clients : ∀ a ∈ seen, ∀ b ∈ seen, H.digest a.1 = H.digest b.1 → a.1 = b.1
  tree : ∀ a ∈ seen, ∀ j, ∀ b ∈ (g j).entries, H.digest a.1 = H.digest ((g j).pk, b) → a.1 = ((g j).pk, b)

theorem safe {ks : List Key} {g : Fin (n + 1) → Gen S F Sh C A} {seen : List (Placed S F C × Key)}
    (hb : ∀ a ∈ seen, Built c H a) (h : ∀ b ∈ suspects c H ks g seen, ¬ b.Holds c H) : Safe c H ks g seen := by
  simp only [suspects, List.mem_append, List.mem_flatMap, List.mem_map, or_imp, forall_and] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨fun j k k' a b => by_contra fun ne => ?_, fun a ha b hb' e => by_contra fun ne => ?_,
    fun a ha k hk s => by_contra fun ne => ?_, fun a ha b hb' e => by_contra fun ne => ?_, fun a ha j b hb' e => by_contra fun ne => ?_⟩
  · exact h1 _ ⟨j, List.mem_finRange j, (k, k'), List.pair_mem_product.2 ⟨a.1, b.1⟩, rfl⟩ ⟨ne, a.2.trans b.2.symm⟩
  · exact h2 _ ⟨a, ha, b.2, .inl ⟨b, hb', rfl⟩, rfl⟩ ⟨ne, (hb a ha).trans (e ▸ (hb b hb').symm)⟩
  · exact h2 _ ⟨a, ha, _, .inr ⟨k, hk, rfl⟩, rfl⟩ ⟨ne, (hb a ha).trans s.symm⟩
  · exact h3 _ ⟨a, ha, b.1, .inl ⟨b, hb', rfl⟩, rfl⟩ ⟨ne, e⟩
  · exact h3 _ ⟨a, ha, _, .inr ⟨j, List.mem_finRange j, b, hb', rfl⟩, rfl⟩ ⟨ne, e⟩

theorem follow_built (x : X) (p : Pk S F) (y d : F) (l : List (Opening Key C)) :
    ∀ a ∈ (follow c H x p y d l).1, Built c H a := by
  induction l generalizing y d with
  | nil => simp [follow]
  | cons o l ih => exact List.forall_mem_cons.2 ⟨rfl, ih _ _⟩
theorem rebuilt_built (x : X) (p : Pk S F) (a : Answer Key S F C) : ∀ b ∈ a.rebuilt c H x p, Built c H b := by
  cases a with
  | absent y => simp [Answer.rebuilt]
  | present y d chain past =>
    refine List.forall_mem_append.2 ⟨fun b hb => ?_, follow_built _ _ _ _ _⟩
    obtain ⟨a, _, rfl⟩ := List.mem_map.1 hb; rfl

theorem witness {w : Proved c S} {s : Says S F Sh} (h : s ∈ w.shown) : ∃ k k', k ∈ w.keys ∧ k' ∈ w.keys ∧ c.rel s (k, k') := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
  exact ⟨_, _, List.mem_flatMap.2 ⟨x, hx, by simp⟩, List.mem_flatMap.2 ⟨x, hx, by simp⟩, x.2⟩

section Tree
variable {g : Gen S F Sh C A} {e : ℕ} {y : F}
theorem at_some {a : Entry F C} (h : g.at e y = some a) : (y, a) ∈ g.entries ∧ a.epoch ≤ e := by
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h
  have := List.find?_some hb
  simp only [decide_eq_true_eq] at this
  exact ⟨this.1 ▸ List.mem_of_find?_eq_some hb, this.2⟩
theorem at_none : g.at e y = none ↔ ∀ a ∈ g.entries, a.1 = y → e < a.2.epoch := by simp [Gen.at]
theorem same_label (h : (g.entries.map (·.1)).Nodup) {a b : F × Entry F C} (ha : a ∈ g.entries) (hb : b ∈ g.entries)
    (e : a.1 = b.1) : a = b := List.inj_on_of_nodup_map h ha hb e
theorem mem_anchors {a : F × Entry F C} : a ∈ g.anchors ↔ a ∈ g.entries ∧ a.2.kind ≠ .update := by simp [Gen.anchors]
theorem mem_carried {a : F × Entry F C} : a ∈ g.carried ↔ a ∈ g.entries ∧ a.2.kind = .carried := by simp [Gen.carried]
theorem carried_anchor {a : F × Entry F C} (h : a ∈ g.carried) : a ∈ g.anchors :=
  mem_anchors.2 ⟨(mem_carried.1 h).1, by simp [(mem_carried.1 h).2]⟩
end Tree

variable {w : Proved c S} {g : Gen S F Sh C A} {stop e : ℕ}
theorem anchor_ok (h : H.Audited w.shown g stop) {a : F × Entry F C} (ha : a ∈ g.anchors) :
    ∃ k, Has c H w.keys g.pk k ∧ Sealed c H k g.pk a ∧ a.1 = lab c H k g.pk (uOf c H k g.pk a) := by
  obtain ⟨l, hl, m⟩ := h.anchors a ha
  obtain ⟨k, _, hk, _, o, _, r⟩ := witness hl
  exact ⟨k, ⟨hk, o⟩, (r _ m).1, (r _ m).2.symm⟩
theorem direct_ok (h : g.pk.odd = false) {l : List (F × F)} (hl : .direct (H.pub g.pk) l ∈ w.shown) {u y : F} (m : (u, y) ∈ l) :
    ∃ k, Has c H w.keys g.pk k ∧ y = lab c H k g.pk u := by
  obtain ⟨k, _, hk, _, o, _, r⟩ := witness hl
  refine ⟨k, ⟨hk, o⟩, ?_⟩
  simpa [label, Hash.pub, h, lab] using (r _ m).symm

variable (c H) in
/-- Entries of the generation with keys, each at its predecessor's pointer, up to a pointer that is vacant at epoch `e`. -/
def Chain (g : Gen S F Sh C A) (e : ℕ) : F → List (Placed S F C × Key) → Prop
  | y, [] => g.at e y = none
  | y, a :: l => a.1.1 = g.pk ∧ a.1.2.1 = y ∧ a.1.2 ∈ g.entries ∧ Chain g e (c.E a.2 (H.points g.pk y 4)) l
theorem Chain.mono {e' : ℕ} {y : F} {l : List (Placed S F C × Key)} (h : Chain c H g e' y l) (le : e ≤ e') : Chain c H g e y l := by
  induction l generalizing y with
  | nil => exact at_none.2 fun a ha m => le.trans_lt (at_none.1 h a ha m)
  | cons a l ih => exact ⟨h.1, h.2.1, h.2.2.1, ih h.2.2.2⟩
theorem Chain.mem {y : F} {l : List (Placed S F C × Key)} (h : Chain c H g e y l) : ∀ a ∈ l, a.1.2 ∈ g.entries := by
  induction l generalizing y with
  | nil => simp
  | cons a l ih => exact List.forall_mem_cons.2 ⟨h.2.2.1, ih h.2.2.2⟩
/-- Two chains from one label: the second is the first and then entries that start later. -/
theorem Chain.compare (nd : (g.entries.map (·.1)).Nodup) {y : F} {l l' : List (Placed S F C × Key)} (h : Chain c H g e y l)
    (h' : Chain c H g e y l') (early : ∀ a ∈ l, a.1.2.2.epoch ≤ e) (eq : ∀ a ∈ l, ∀ b ∈ l', a.1 = b.1 → a.2 = b.2) :
    ∃ rest, l'.map (·.1) = l.map (·.1) ++ rest ∧ ∀ b ∈ rest.head?, e < b.2.2.epoch ∧ b.2 ∈ g.entries := by
  induction l generalizing y l' with
  | nil =>
    refine ⟨_, rfl, ?_⟩
    cases l' with
    | nil => simp
    | cons b l' => simpa using ⟨at_none.1 h _ h'.2.2.1 h'.2.1, h'.2.2.1⟩
  | cons a l ih =>
    cases l' with
    | nil => exact absurd (at_none.1 h' _ h.2.2.1 h.2.1) (not_lt.2 (early a (by simp)))
    | cons b l' =>
      have e1 : a.1 = b.1 := Prod.ext (h.1.trans h'.1.symm) (same_label nd h.2.2.1 h'.2.2.1 (h.2.1.trans h'.2.1.symm))
      have e2 := eq a (by simp) b (by simp) e1
      obtain ⟨rest, r1, r2⟩ := ih h.2.2.2 (e2 ▸ h'.2.2.2) (fun a m => early a (by simp [m]))
        fun a m b m' => eq a (by simp [m]) b (by simp [m'])
      exact ⟨rest, by simp [r1, e1], r2⟩

variable {G : Fin (n + 1) → Gen S F Sh C A} {seen : List (Placed S F C × Key)} {j : Fin (n + 1)} {x : X} {st : Bool}
theorem follow_chain (s : Safe c H w.keys G seen) (y d : F) (l : List (Opening Key C))
    (hs : (follow c H x (G j).pk y d l).1 ⊆ seen)
    (h : ∀ b ∈ (follow c H x (G j).pk y d l).1,
      ((G j).at e b.1.2.1).map (fun a => H.digest ((G j).pk, b.1.2.1, a)) = some (H.digest b.1))
    (v : (G j).at e (follow c H x (G j).pk y d l).2 = none) :
    Chain c H (G j) e y (follow c H x (G j).pk y d l).1 ∧ ∀ a ∈ (follow c H x (G j).pk y d l).1, a.1.2.2.epoch ≤ e := by
  induction l generalizing y d with
  | nil => exact ⟨v, by simp [follow]⟩
  | cons o l ih =>
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 h
    obtain ⟨a, ha, da⟩ := Option.map_eq_some_iff.1 h1
    have e1 := s.tree _ (hs (List.mem_cons_self ..)) j _ (at_some ha).1 da.symm
    have := ih _ _ (fun _ m => hs (List.mem_cons_of_mem _ m)) h2 v
    have e2 : (rebuild c H x (G j).pk y d o).2 = (y, a) := congrArg Prod.snd e1
    exact ⟨⟨rfl, rfl, e2 ▸ (at_some ha).1, this.1⟩, List.forall_mem_cons.2 ⟨by
      show (rebuild c H x (G j).pk y d o).2.2.epoch ≤ e
      rw [e2]; exact (at_some ha).2, this.2⟩⟩

variable (c H) in
def older (x : X) (a : Pk S F × F × F × Opening Key C) : Placed S F C × Key := (rebuild c H x a.1 a.2.1 a.2.2.1 a.2.2.2, a.2.2.2.r)
variable (c H) in
/-- The older records lead back from what the entry takes. -/
def Tail (st : Bool) (x : X) (k : Key) (p : Pk S F) (a : F × Entry F C) (ps : List (Pk S F × F × F × Opening Key C)) : Prop :=
  if a.2.kind = .registered then ps = [] else Back c H st x (dOf c H k p a) ps
theorem opened [CharP F 2] {k : Key} {p : Pk S F} {y d : F} {o : Opening Key C} (h : o.r = rk c H k p (rebuild c H x p y d o).2) :
    uOf c H k p (rebuild c H x p y d o).2 = H.name x ∧ dOf c H k p (rebuild c H x p y d o).2 = d := by
  unfold uOf dOf; rw [← h]
  simp [rebuild, add_assoc, CharTwo.add_self_eq_zero]

/-- What an accepted lookup of a present name shows. -/
theorem present_ok [CharP F 2] (s : Safe c H w.keys G seen) (au : H.Audited w.shown (G j) stop) {y d : F} {chain past}
    (hs : (Answer.present y d chain past).rebuilt c H x (G j).pk ⊆ seen)
    (h : Accepts c H st w.shown (G j) e x (.present y d chain past)) :
    ∃ k a r l, Has c H w.keys (G j).pk k ∧ a ∈ (G j).anchors ∧ a.1 = y ∧ uOf c H k (G j).pk a = H.name x ∧
      Tail c H st x k (G j).pk a past ∧ (follow c H x (G j).pk y d chain).1 = (((G j).pk, a), r) :: l ∧
      Chain c H (G j) e y (follow c H x (G j).pk y d chain).1 ∧ ∀ a ∈ (follow c H x (G j).pk y d chain).1, a.1.2.2.epoch ≤ e := by
  obtain ⟨-, -, -, o, l, rfl, k1, -, bk, h1, h2⟩ := h
  have hs' : (follow c H x (G j).pk y d (o :: l)).1 ⊆ seen := fun _ m => hs (List.mem_append_right _ m)
  have ch := follow_chain s y d _ hs' h1 (Option.map_eq_none_iff.1 h2)
  have an : (rebuild c H x (G j).pk y d o).2 ∈ (G j).anchors := mem_anchors.2 ⟨ch.1.2.2.1, k1⟩
  obtain ⟨k, hk, se, -⟩ := anchor_ok au an
  have op := opened (x := x) (p := (G j).pk) (y := y) (d := d) (o := o) (s.ours _ (hs' (List.mem_cons_self ..)) k hk.1 se)
  refine ⟨k, _, _, _, hk, an, rfl, op.1, ?_, rfl, ch⟩
  unfold Tail; rw [op.2]
  show if o.kind = .registered then _ else _
  cases hk : o.kind <;> simp_all
theorem anchor_label (s : Safe c H w.keys G seen) (au : H.Audited w.shown (G j) stop) {k : Key} (hk : Has c H w.keys (G j).pk k)
    {a : F × Entry F C} (ha : a ∈ (G j).anchors) : Sealed c H k (G j).pk a ∧ a.1 = lab c H k (G j).pk (uOf c H k (G j).pk a) := by
  obtain ⟨k', hk', r⟩ := anchor_ok au ha
  exact s.key j _ _ hk' hk ▸ r
theorem lookup_label [CharP F 2] (s : Safe c H w.keys G seen) (au : H.Audited w.shown (G j) stop) {a : Answer Key S F C}
    (hs : a.rebuilt c H x (G j).pk ⊆ seen) (h : Accepts c H st w.shown (G j) e x a) :
    ∃ k, Has c H w.keys (G j).pk k ∧ a.label = lab c H k (G j).pk (H.name x) := by
  cases a with
  | absent y => obtain ⟨-, -, ⟨l, hl, m⟩, -⟩ := h; exact direct_ok au.even hl m
  | present y d chain past =>
    obtain ⟨k, a, -, -, hk, an, rfl, u, -⟩ := present_ok s au hs h
    exact ⟨k, hk, u ▸ (anchor_label s au hk an).2⟩
theorem lemma3_proof : Lemma3 := by
  intro X Key S F Sh C Sd A _ _ c H w g stop e x a st ⟨_, _⟩ au h nb
  have s := safe (rebuilt_built x g.pk a) nb
  obtain ⟨k, hk, l⟩ := lookup_label (G := fun _ : Fin 1 => g) (j := 0) s au (List.Subset.refl _) h
  exact ⟨⟨k, hk⟩, fun k' m o => s.key 0 k k' hk ⟨m, o⟩ ▸ l⟩
end Vrf.Transparency.Anchored
